import VerifiedTalmud.Catalog
/-! 9:4:3–4. The flags mark a courtyard or alley and a house; the house is not treated like a bridge. Week 0 is this Sabbath and week 1 the coming one. -/
namespace Talmud.HouseIsNotLikeABridge
open Catalog

def paragraph3 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "לֹא", "אָמַר", "רִבִּי", "לִיעֶזֶר", "אֶלָּא", "בְחָצֵר", "וּבְמָבוֹי.", "אֲבָל", "בַּבַּיִת", "כְּגֶשֶׁר", "הוּא."]
def paragraph4 : List String := ["רַב", "וְרִבִּי", "יוֹחָנָן", "אָמְרֵי.", "אָסוּר", "בֵּין", "בְּשַׁבָּת", "זוֹ", "בֵין", "בְּשַׁבָּת", "הַבָּאָה."]

def words : List String := paragraph3 ++ paragraph4
abbrev eliezerRule (enclosure house : Bool) : Bool := enclosure && !house
abbrev forbiddenOn (rule : Bool) (week : Nat) : Bool := rule && week ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 1 = ["לִיעֶזֶר"]) else
  if p = «rav» then decide ((words.drop 14).take 1 = ["רַב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 6 = ["לֹא", "אָמַר", "רִבִּי", "לִיעֶזֶר", "אֶלָּא", "בְחָצֵר"]) ∧
    (eliezerRule true h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 6 = ["אָסוּר", "בֵּין", "בְּשַׁבָּת", "זוֹ", "בֵין", "בְּשַׁבָּת"]) ∧
    (forbiddenOn true 0 = true ∧ forbiddenOn true 1 = true ∧ forbiddenOn true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseIsNotLikeABridge
