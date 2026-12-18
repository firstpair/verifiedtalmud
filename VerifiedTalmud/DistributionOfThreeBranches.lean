import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 92a:5. The alternatives Rav Ḥiyya bar Abba transmits from Rav are exactly the positive distributions of three between the two regions. If the first region loses its majority between two generations described by Rav, its count falls by one and the second region’s count rises by one. -/
namespace Talmud.DistributionOfThreeBranches
open Catalog

def words : List String := ["(בראשית", "מ,", "י)", "ובגפן", "שלשה", "שריגים", "אמר", "רב", "חייא", "בר", "אבא", "אמר", "רב", "אלו", "ג'", "שרי", "גאים", "היוצאים", "מישראל", "בכל", "דור", "ודור", "פעמים", "ששנים", "כאן", "ואחד", "בארץ", "ישראל", "פעמים", "ששנים", "בארץ", "ישראל", "ואחד", "כאן", "יהיבו", "רבנן", "עינייהו", "ברבנא", "עוקבא", "ורבנא", "נחמיה", "בני", "ברתיה", "דרב"]

def splitLeaders (here there : Nat) := (here = 2 ∧ there = 1) ∨ (here = 1 ∧ there = 2)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "אלו"]) else
  if p = «rav-hiyya-b-abba» then decide ((words.drop 7).take 4 = ["רב", "חייא", "בר", "אבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbana-ukva» then decide ((words.drop 37).take 2 = ["ברבנא", "עוקבא"]) else
  if p = «rabbana-nehemyah-brother-of-the-exilarch» then decide ((words.drop 39).take 2 = ["ורבנא", "נחמיה"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rabbana-ukva» = true ∧
     participant «rabbana-nehemyah-brother-of-the-exilarch» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-abba» = true ∧
     (words.drop 22).take 12 = ["פעמים", "ששנים", "כאן", "ואחד", "בארץ", "ישראל", "פעמים", "ששנים", "בארץ", "ישראל", "ואחד", "כאן"]) ∧
    (splitLeaders a b ↔ a+b = 3 ∧ 0 < a ∧ 0 < b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold splitLeaders
  omega

theorem consequence (a b c d : Nat) :
    (participant «rabbana-ukva» = true ∧
     participant «rabbana-nehemyah-brother-of-the-exilarch» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-abba» = true ∧
     (words.drop 13).take 9 = ["אלו", "ג'", "שרי", "גאים", "היוצאים", "מישראל", "בכל", "דור", "ודור"] ∧
     (words.drop 22).take 6 = ["פעמים", "ששנים", "כאן", "ואחד", "בארץ", "ישראל"]) ∧
    (splitLeaders a b → splitLeaders c d → a > b → c < d → a = c+1 ∧ d = b+1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold splitLeaders
  omega

end Talmud.DistributionOfThreeBranches
