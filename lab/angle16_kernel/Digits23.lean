import Kernel23

open Lasserre3CyclicSOS Angle16 Angle16.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel23

theorem digitsAt0 : [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11].all (validRow 277) = true := by decide +kernel
theorem digitsAt12 : [r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23].all (validRow 277) = true := by decide +kernel
theorem digitsAt24 : [r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35].all (validRow 277) = true := by decide +kernel
theorem digitsAt36 : [r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47].all (validRow 277) = true := by decide +kernel
theorem digitsAt48 : [r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59].all (validRow 277) = true := by decide +kernel
theorem digitsAt60 : [r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71].all (validRow 277) = true := by decide +kernel
theorem digitsAt72 : [r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83].all (validRow 277) = true := by decide +kernel
theorem digitsAt84 : [r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95].all (validRow 277) = true := by decide +kernel
theorem digitsAt96 : [r96,r97,r98,r99,r100,r101,r102,r103,r104,r105,r106,r107].all (validRow 277) = true := by decide +kernel
theorem digitsAt108 : [r108,r109,r110,r111,r112,r113,r114,r115,r116,r117,r118,r119].all (validRow 277) = true := by decide +kernel
theorem digitsAt120 : [r120,r121,r122,r123,r124,r125,r126,r127,r128,r129,r130,r131].all (validRow 277) = true := by decide +kernel
theorem digitsAt132 : [r132,r133,r134,r135,r136,r137,r138,r139,r140,r141,r142,r143].all (validRow 277) = true := by decide +kernel
theorem digitsAt144 : [r144,r145,r146,r147,r148,r149,r150,r151,r152,r153,r154,r155].all (validRow 277) = true := by decide +kernel
theorem digitsAt156 : [r156,r157,r158,r159,r160,r161,r162,r163,r164,r165,r166,r167].all (validRow 277) = true := by decide +kernel
theorem digitsAt168 : [r168,r169,r170,r171,r172,r173,r174,r175,r176,r177,r178,r179].all (validRow 277) = true := by decide +kernel
theorem digitsAt180 : [r180,r181,r182,r183,r184,r185,r186,r187,r188,r189,r190,r191].all (validRow 277) = true := by decide +kernel
theorem digitsAt192 : [r192,r193,r194,r195,r196,r197,r198,r199,r200,r201,r202,r203].all (validRow 277) = true := by decide +kernel
theorem digitsAt204 : [r204,r205,r206,r207,r208,r209,r210,r211,r212,r213,r214,r215].all (validRow 277) = true := by decide +kernel
theorem digitsAt216 : [r216,r217,r218,r219,r220,r221,r222,r223,r224,r225,r226,r227].all (validRow 277) = true := by decide +kernel
theorem digitsAt228 : [r228,r229,r230,r231,r232,r233,r234,r235,r236,r237,r238,r239].all (validRow 277) = true := by decide +kernel
theorem digitsAt240 : [r240,r241,r242,r243,r244,r245,r246,r247,r248,r249,r250,r251].all (validRow 277) = true := by decide +kernel
theorem digitsAt252 : [r252,r253,r254,r255,r256,r257,r258,r259,r260,r261,r262,r263].all (validRow 277) = true := by decide +kernel
theorem digitsAt264 : [r264,r265,r266,r267,r268,r269,r270,r271,r272,r273,r274,r275].all (validRow 277) = true := by decide +kernel
theorem digitsAt276 : [r276].all (validRow 277) = true := by decide +kernel
theorem digits : rs.all (validRow 277) = true :=
  (combine (combine (combine (combine digitsAt0 (combine digitsAt12 digitsAt24)) (combine digitsAt36 (combine digitsAt48 digitsAt60))) (combine (combine digitsAt72 (combine digitsAt84 digitsAt96)) (combine digitsAt108 (combine digitsAt120 digitsAt132)))) (combine (combine (combine digitsAt144 (combine digitsAt156 digitsAt168)) (combine digitsAt180 (combine digitsAt192 digitsAt204))) (combine (combine digitsAt216 (combine digitsAt228 digitsAt240)) (combine digitsAt252 (combine digitsAt264 digitsAt276)))))
end Kernel23
