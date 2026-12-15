import VerifiedTalmud.Catalog
/-! 8:1:5. The flags mark that a man inherits from his mother and that he inherits from his wife. The Mishnah lists both; either is a case of a man inheriting. Rebbi Isaac (rabbi-yitzhak, the Amora) says he could not enumerate all cases, so he stated the rule as two: one clause each for mother and wife. -/
namespace Talmud.ManFromMotherAndFromWife
open Catalog

def words : List String := ["וְהָאִישׁ", "אֶת", "אִמּוֹ", "וְהָאִישׁ", "אֶת", "אִשְׁתּוֹ.", "לֹא", "הוּא", "הָאִישׁ", "אֶת", "אִמּוֹ", "הוּא", "הָאִישׁ", "אֶת", "אִשְׁתּוֹ.", "רִבִּי", "יִצְחָק", "בָּעֵי", "מֵימַר", "פנסטה", "וְלָא", "אַשְׁכָּח.", "וָמַר", "הָדָא", "הִילְכְתָא", "תִינְיָיתָא."]

abbrev inherits (fromMother fromWife : Bool) : Bool := fromMother || fromWife
abbrev statedRules (mother wife : Nat) : Nat := mother + wife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 15).take 2 = ["רִבִּי", "יִצְחָק"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 6).take 9 = ["לֹא", "הוּא", "הָאִישׁ", "אֶת", "אִמּוֹ", "הוּא", "הָאִישׁ", "אֶת", "אִשְׁתּוֹ."]) ∧
    (inherits m w = true ↔ m = true ∨ w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 22).take 4 = ["וָמַר", "הָדָא", "הִילְכְתָא", "תִינְיָיתָא."]) ∧
    (statedRules 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManFromMotherAndFromWife
