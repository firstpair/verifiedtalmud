import VerifiedTalmud.Catalog
/-! 9:1:4. Restrict attention to the stated acts involving the mother or the daughter. For either case the text places the marriage first. It does not decide the reverse order here. A strict reading of the time condition precludes counting the reverse sequence as another instance of the same examples. -/
namespace Talmud.YohananOnThePriorMarriage
open Catalog

def words : List String := ["הָאוֹנֵס", "וְהַמְפַתֶּה", "עַל", "הַנְּשׂוּאָה", "חַיָיב.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "דֶּרֶךְ", "נִישּׂוּאִין", "שָׁנוּ.", "נָשָׂא", "אִשָּׁה", "וְאַחַר", "כָּךְ", "אָנַס", "אֶת", "אִמָּהּ", "חַיָיב.", "נָשָׂא", "אִשָּׁה", "וְאַחַר", "כָּךְ", "פִּיתָּה", "אֶת", "בִּתָּהּ", "חַיָיב."]

def listed (marriage act : Nat) (mother daughter : Bool) := marriage < act ∧ (mother = true ∨ daughter = true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (m a : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 8 = ["נָשָׂא", "אִשָּׁה", "וְאַחַר", "כָּךְ", "אָנַס", "אֶת", "אִמָּהּ", "חַיָיב."] ∧
     (words.drop 19).take 8 = ["נָשָׂא", "אִשָּׁה", "וְאַחַר", "כָּךְ", "פִּיתָּה", "אֶת", "בִּתָּהּ", "חַיָיב."]) ∧
    (listed m a true false ∧ listed m a false true ↔ m < a) := by
  refine ⟨by decide, ?_⟩
  simp [listed]

theorem consequence (m a : Nat) (x y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 3 = ["דֶּרֶךְ", "נִישּׂוּאִין", "שָׁנוּ."]) ∧
    (listed m a x y → ¬ listed a m x y) := by
  refine ⟨by decide, ?_⟩
  unfold listed
  intro h j
  omega

end Talmud.YohananOnThePriorMarriage
