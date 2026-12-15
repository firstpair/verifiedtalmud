import VerifiedTalmud.Catalog
/-! 6:4:8. The numbers are the reach of an imagined metal spit and the reach that was intended. There one considers it as if a metal spit were stuck in it. The numbers are as before. It extends as far as was intended. Jerusalem Talmud שמעון בר בא is taken to be rabbi-shimon-b-abba. -/
namespace Talmud.MetalSpitOrIntendedReach
open Catalog

def words : List String := ["תַּמָּן", "אָמַר", "אַתְּ", "רוֹאֶה", "כִּילּוֹ", "שְׁפוּד", "שֶׁל", "מַתֶּכֶת", "תָּחוּב", "בּוֹ.", "שִׁמְעוֹן", "בַּר", "בָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "עַד", "מָקוֹם", "שֶׁהוּא", "נִקְמָן."]

abbrev measuredTo (spitView : Bool) (spitLength intendedLength : Nat) : Nat := if spitView then spitLength else intendedLength

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 10).take 3 = ["שִׁמְעוֹן", "בַּר", "בָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (s i : Nat) :
    (inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["אַתְּ", "רוֹאֶה", "כִּילּוֹ", "שְׁפוּד", "שֶׁל", "מַתֶּכֶת"]) ∧
    (measuredTo true s i = s) := by
  refine ⟨by decide, ?_⟩
  simp [measuredTo]

theorem consequence (s i : Nat) :
    (inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 3 = ["עַד", "מָקוֹם", "שֶׁהוּא"]) ∧
    (measuredTo false s i = i) := by
  refine ⟨by decide, ?_⟩
  simp [measuredTo]

end Talmud.MetalSpitOrIntendedReach
