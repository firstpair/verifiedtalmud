import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 117a:18. The first flag marks a mother-in-law at the time of testimony, the second that she foresees the husband dying and the wife falling before her son as yavam. A later mother-in-law is suspect only if she anticipates that. The flags are as before. Rav Aḥa bar Avya reports that it was raised in Eretz Yisrael; a present mother-in-law is disqualified in any case by the mishna. -/
namespace Talmud.RavAhaBarAvyaOnTheLaterMotherInLaw
open Catalog

def words : List String := ["אמר", "רב", "אחא", "בר", "עויא", "בעי", "במערבא", "חמותה", "הבאה", "לאחר", "מיכן", "מהו", "מי", "מסקה", "אדעתה", "דמית", "בעל", "ונפלה", "קמי", "יבם", "וסניא", "לה", "או", "לא"]

abbrev suspectOfHatred (presentMotherInLaw futureHatredForeseen : Bool) : Bool := presentMotherInLaw || futureHatredForeseen

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-avya» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "עויא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-aha-b-avya» = true ∧
     (words.drop 7).take 5 = ["חמותה", "הבאה", "לאחר", "מיכן", "מהו"]) ∧
    (suspectOfHatred false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-aha-b-avya» = true ∧
     (words.drop 0).take 7 = ["אמר", "רב", "אחא", "בר", "עויא", "בעי", "במערבא"]) ∧
    (suspectOfHatred true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavAhaBarAvyaOnTheLaterMotherInLaw
