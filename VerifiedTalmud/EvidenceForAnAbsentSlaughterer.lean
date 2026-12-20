import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2b:9–10. Under Rabba bar Ulla’s reading even ordinary meat is at issue here. Test only the three named concerns, with no assumption that a member of any category actually committed a fault. Each risk separately defeats clearance. Model the concern about touching the meat, taking all other requirements as met. In the permitted ordinary case observation adds nothing. For the consecrated case a declaration is enough, leaving a use for witnesses when the person is unavailable. -/
namespace Talmud.EvidenceForAnAbsentSlaughterer
open Catalog

def paragraph9 : List String := ["חוץ", "מחרש", "שוטה", "וקטן", "דאפילו", "בחולין", "גרידי", "דיעבד", "נמי", "לא", "שמא", "ישהו", "שמא", "ידרסו", "ושמא", "יחלידו"]
def paragraph10 : List String := ["וכולן", "ששחטו", "אהייא", "אילימא", "אחרש", "שוטה", "וקטן", "עלה", "קאי", "ואם", "שחטו", "מיבעי", "ליה", "אלא", "אטמא", "בחולין", "הא", "אמרת", "לכתחלה", "נמי", "שחיט"]
def context2bp6 : List String := ["אמר", "רבה", "בר", "עולא", "הכי", "קתני", "הכל", "שוחטין", "ואפי'", "טמא", "בחולין", "טמא", "בחולין", "מאי", "למימרא", "בחולין", "שנעשו", "על", "טהרת", "הקדש", "וקסבר", "חולין", "שנעשו", "על", "טהרת", "הקדש", "כקדש", "דמו"]
def context2bp8 : List String := ["ובמוקדשים", "לא", "ישחוט", "שמא", "יגע", "בבשר", "ואם", "שחט", "ואומר", "ברי", "לי", "שלא", "נגעתי", "שחיטתו", "כשרה"]
def context2bp11 : List String := ["ואלא", "אטמא", "במוקדשים", "בברי", "לי", "סגי", "דליתיה", "קמן", "דנשייליה"]
def words : List String := paragraph9 ++ paragraph10

def defect (delay press conceal : Bool) := delay || press || conceal
def established (ordinary respondent observers : Bool) := ordinary || respondent || observers

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-ulla» then decide ((context2bp6.drop 0).take 4 = ["אמר", "רבה", "בר", "עולא"]) else
  false

theorem risks (a b c : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 10).take 6 = ["שמא", "ישהו", "שמא", "ידרסו", "ושמא", "יחלידו"]) ∧
    (defect a b c = false ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem independentUse (ordinary answers : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (context2bp8.drop 8).take 5 = ["ואומר", "ברי", "לי", "שלא", "נגעתי"] ∧
     (context2bp11.drop 6).take 3 = ["דליתיה", "קמן", "דנשייליה"] ∧
     (words.drop 29).take 8 = ["אלא", "אטמא", "בחולין", "הא", "אמרת", "לכתחלה", "נמי", "שחיט"]) ∧
    (established ordinary answers true ≠ established ordinary answers false ↔ ordinary = false ∧ answers = false) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> cases answers <;> decide

end Talmud.EvidenceForAnAbsentSlaughterer
