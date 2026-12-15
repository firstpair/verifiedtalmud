import VerifiedTalmud.Catalog
/-! 65b:11–12. Rava would cite the mishna; Rav Ḥisda held that an incident carries more weight. The first flag says the source records an incident, the second that it is in the mishna; either makes it a proof, and Rav Ḥisda preferred the incident. Rav Ḥisda is named only in the English, so he is not listed. They followed “our Sages”, who voted that the groom completes the intercourse of the mitzva and then separates. The first flag is the act of the mitzva, the second the ruling of our Sages. -/
namespace Talmud.IncidentOutweighsTheMishna
open Catalog

def paragraph11 : List String := ["א\"ל", "רבא", "הדורי", "אפירכא", "למה", "לי", "אותיב", "ממתני'", "הוא", "סבר", "מעשה", "רב"]
def paragraph12 : List String := ["מ\"מ", "לרב", "ושמואל", "קשיא", "אינהו", "דעבדו", "כרבותינו", "דתניא", "רבותינו", "חזרו", "ונמנו", "בועל", "בעילת", "מצוה", "ופורש"]

def words : List String := paragraph11 ++ paragraph12
abbrev chosenProof (recordsIncident inMishna : Bool) : Bool := recordsIncident || inMishna
abbrev separatesAfter (mitzvaAct ourSagesRule : Bool) : Bool := mitzvaAct && ourSagesRule

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["א\"ל", "רבא"]) else
  if p = «rav» then decide ((words.drop 13).take 2 = ["לרב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 2 = ["ושמואל", "קשיא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 6 = ["אותיב", "ממתני'", "הוא", "סבר", "מעשה", "רב"]) ∧
    (chosenProof true m = true ∧ chosenProof false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 7 = ["רבותינו", "חזרו", "ונמנו", "בועל", "בעילת", "מצוה", "ופורש"]) ∧
    (separatesAfter true true = true ∧ separatesAfter m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.IncidentOutweighsTheMishna
