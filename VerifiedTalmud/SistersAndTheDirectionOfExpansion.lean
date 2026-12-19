import VerifiedTalmud.Catalog
/-! 32b:3–4. Test Rabbi Abbahu’s explanation of Rabbi Yosei. With other brothers in the comparison, the extension to additional men works only when the surviving brother marries first. The counterproposal broadens the range of women for the same man. In the two sequences these changes affect different dimensions. -/
namespace Talmud.SistersAndTheDirectionOfExpansion
open Catalog

def paragraph3 : List String := ["אלא", "היכא", "דנשא", "מת", "ואח\"כ", "נשא", "חי", "מאי", "איסור", "מוסיף", "איכא"]
def paragraph4 : List String := ["וכ\"ת", "מגו", "דאיתסר", "בכולהו", "אחוותא", "האי", "איסור", "כולל", "הוא"]

def words : List String := paragraph3 ++ paragraph4
def context32bp1 : List String := ["אמר", "ר'", "אבהו", "מודה", "ר'", "יוסי", "באיסור", "מוסיף"]
def context32bp2 : List String := ["תינח", "היכא", "דנשא", "חי", "ואח\"כ", "נשא", "מת", "מגו", "דאתוסף", "איסור", "לגבי", "אחים", "אתוסף", "איסור", "לגבי", "דידיה"]
def addsPeople (livingFirst otherBrothers : Bool) := livingFirst && otherBrothers
def addsCases (livingFirst otherSisters : Bool) := !livingFirst && otherSisters
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context32bp1.drop 1).take 2 = ["ר'", "אבהו"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context32bp1.drop 4).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (brothers : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 10 = ["היכא", "דנשא", "מת", "ואח\"כ", "נשא", "חי", "מאי", "איסור", "מוסיף", "איכא"]) ∧
    (((context32bp2.drop 7).take 5 = ["מגו", "דאתוסף", "איסור", "לגבי", "אחים"]) ∧ (addsPeople true brothers ≠ addsPeople false brothers ↔ brothers = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases brothers <;> decide

theorem consequence (first sisters brothers : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 8 = ["מגו", "דאיתסר", "בכולהו", "אחוותא", "האי", "איסור", "כולל", "הוא"]) ∧
    (((context32bp2.drop 7).take 5 = ["מגו", "דאתוסף", "איסור", "לגבי", "אחים"]) ∧ (addsCases first sisters = true → addsPeople first brothers = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> cases sisters <;> cases brothers <;> decide

end Talmud.SistersAndTheDirectionOfExpansion
