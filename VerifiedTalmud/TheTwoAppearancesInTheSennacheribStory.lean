import VerifiedTalmud.Catalog
/-! 96a:1. The dialogue starts on 95b. Sennacherib asks how his appearance might change. The account distinguishes that request from what he sees at the house. The ministering angels appear as men grinding date pits. Only their entry in this comparison records that appearance. -/
namespace Talmud.TheTwoAppearancesInTheSennacheribStory
open Catalog

def words : List String := ["ושני", "נפשך", "במאי", "אישני", "אמר", "ליה", "זיל", "אייתי", "לי", "מספרא", "ואיגזייך", "אנא", "מהיכא", "אייתי", "א\"ל", "עול", "לההוא", "ביתא", "ואייתי", "אזל", "אשכחינהו", "אתו", "מלאכי", "שרת", "ואידמו", "ליה", "כגברי", "והוו", "קא", "טחני", "קשייתא"]

abbrev described826 := [("Sennacherib","requested change"),("angels","appeared as men")]

def inPassage (p : Person) : Bool :=
  if p = «sennacherib» then decide ((words.drop 2).take 2 = ["במאי", "אישני"]) else
  false

theorem textualCase  :
    (inPassage «sennacherib» = true ∧
     (words.drop 0).take 4 = ["ושני", "נפשך", "במאי", "אישני"]) ∧
    (described826.head? = some ("Sennacherib","requested change")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «sennacherib» = true ∧
     (words.drop 21).take 10 = ["אתו", "מלאכי", "שרת", "ואידמו", "ליה", "כגברי", "והוו", "קא", "טחני", "קשייתא"]) ∧
    ((described826.filter (fun x => x.2 == "appeared as men")).map Prod.fst = ["angels"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoAppearancesInTheSennacheribStory
