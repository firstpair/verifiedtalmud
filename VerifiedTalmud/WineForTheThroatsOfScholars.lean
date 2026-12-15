import VerifiedTalmud.Catalog
/-! 71a:18–19. The flags mark that one gives Torah scholars to drink and that it is wine. Rabbi Berekhya reads “to you, men (ishim), do I call” as the fire-offerings (ishim): filling the throats of scholars with wine is like pouring it on the altar. The flags mark that Torah is ceasing from his offspring and that he marries a scholar’s daughter. If it is ceasing, the Torah returns through marrying a scholar’s daughter, as the verse says the root will sprout again “through the scent of water”. -/
namespace Talmud.WineForTheThroatsOfScholars
open Catalog

def paragraph18 : List String := ["(משלי", "ח,", "ד)", "אליכם", "אישים", "אקרא", "אמר", "רבי", "ברכיה", "אלו", "תלמידי", "חכמים", "שדומין", "לנשים", "ועושין", "גבורה", "כאנשים", "ואמר", "רבי", "ברכיה", "הרוצה", "לנסך", "יין", "על", "גבי", "המזבח", "ימלא", "גרונם", "של", "תלמידי", "חכמים", "יין", "שנאמר", "אליכם", "אישים", "אקרא"]
def paragraph19 : List String := ["ואמר", "רבי", "ברכיה", "אם", "רואה", "אדם", "שתורה", "פוסקת", "מזרעו", "ישא", "בת", "תלמיד", "חכם", "שנאמר", "(איוב", "יד,", "ח)", "אם", "יזקין", "בארץ", "שרשו", "ובעפר", "ימות", "גזעו"]

def words : List String := paragraph18 ++ paragraph19
abbrev likeLibation (p : Person) (fillsScholars withWine : Bool) : Bool := decide (p = «rabbi-berekhyah») && fillsScholars && withWine
abbrev torahReturns (ceasing marriesScholarsDaughter : Bool) : Bool := !ceasing || marriesScholarsDaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-berekhyah» then decide ((words.drop 7).take 2 = ["רבי", "ברכיה"]) else
  false

theorem textualCase (f w : Bool) :
    (inPassage «rabbi-berekhyah» = true ∧
     (words.drop 20).take 12 = ["הרוצה", "לנסך", "יין", "על", "גבי", "המזבח", "ימלא", "גרונם", "של", "תלמידי", "חכמים", "יין"]) ∧
    (likeLibation «rabbi-berekhyah» f w = true ↔ f = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (c m : Bool) :
    (inPassage «rabbi-berekhyah» = true ∧
     (words.drop 39).take 10 = ["אם", "רואה", "אדם", "שתורה", "פוסקת", "מזרעו", "ישא", "בת", "תלמיד", "חכם"]) ∧
    (torahReturns c m = true ↔ c = false ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.WineForTheThroatsOfScholars
