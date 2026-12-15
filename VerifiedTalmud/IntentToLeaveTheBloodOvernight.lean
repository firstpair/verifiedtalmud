import VerifiedTalmud.Catalog
/-! 18a:2–3. The first flag marks blood actually left overnight, the second an intention to leave it. Rabbi Yehuda reasons that what disqualifies when done also disqualifies when intended. The first flag marks the view of Rabbi Eliezer, the second the intention to leave the blood overnight. Even here Rabbi Eliezer disqualifies and the Rabbis deem it fit. The reporter Rabbi Elazar is not named in the theorem; the disputant is taken to be Rabbi Eliezer ben Hyrcanus of the mishna. -/
namespace Talmud.IntentToLeaveTheBloodOvernight
open Catalog

def paragraph2 : List String := ["דתניא", "אמר", "להם", "רבי", "יהודה", "אי", "אתם", "מודים", "לי", "שאם", "הניחו", "למחר", "שפסול", "חישב", "להניחו", "למחר", "נמי", "פסול"]
def paragraph3 : List String := ["ואתא", "ר'", "אלעזר", "למימר", "אף", "בזו", "ר'", "אליעזר", "פוסל", "וחכמים", "מכשירין"]

def words : List String := paragraph2 ++ paragraph3
abbrev unfitByYehuda (leftOvernight intendedOvernight : Bool) : Bool := leftOvernight || intendedOvernight
abbrev eliezerDisqualifies (eliezer intendedOvernight : Bool) : Bool := eliezer && intendedOvernight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 8 = ["אי", "אתם", "מודים", "לי", "שאם", "הניחו", "למחר", "שפסול"]) ∧
    (unfitByYehuda l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 4 = ["אליעזר", "פוסל", "וחכמים", "מכשירין"]) ∧
    (eliezerDisqualifies e true = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.IntentToLeaveTheBloodOvernight
