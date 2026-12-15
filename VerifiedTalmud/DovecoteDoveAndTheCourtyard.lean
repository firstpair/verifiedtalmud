import VerifiedTalmud.Catalog
/-! 102a:18–19. The first flag marks that the doves are owned, the second the rabbinic ordinance for the ways of peace. The baraita treats the doves as ownerless, yet forbids taking them as robbery because of the ways of peace. The first flag marks Rabbi Yose son of Rabbi Hanina’s rule that a courtyard acquires without its owner’s knowledge, the second that the nest is in the owner’s dovecote. Under that rule the eggs would already be his, and “if it happened before you” excludes what is ready at hand, so the baraita’s ruling that the mitzva applies challenges the rule. -/
namespace Talmud.DovecoteDoveAndTheCourtyard
open Catalog

def paragraph18 : List String := ["מיתיבי", "יוני", "שובך", "ויוני", "עלייה", "חייבות", "בשילוח", "ואסורות", "בגזל", "מפני", "דרכי", "שלום"]
def paragraph19 : List String := ["ואם", "איתא", "להא", "דאמר", "רבי", "יוסי", "בר'", "חנינא", "חצרו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו", "קרי", "כאן", "(דברים", "כב,", "ו)", "כי", "יקרא", "פרט", "למזומן"]

def words : List String := paragraph18 ++ paragraph19
abbrev robberyBan (owned waysOfPeace : Bool) := owned || waysOfPeace
abbrev acquired (courtyardRule ownersDovecote : Bool) := courtyardRule && ownersDovecote
abbrev sendingApplies (courtyardRule ownersDovecote : Bool) := !acquired courtyardRule ownersDovecote

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 16).take 4 = ["רבי", "יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 5 = ["ואסורות", "בגזל", "מפני", "דרכי", "שלום"]) ∧
    (robberyBan false true = true ∧ robberyBan false false = false ∧ robberyBan true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 20).take 7 = ["חצרו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו"]) ∧
    (sendingApplies true true = false ∧ sendingApplies false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DovecoteDoveAndTheCourtyard
