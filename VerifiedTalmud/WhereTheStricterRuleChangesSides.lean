import VerifiedTalmud.Catalog
/-! 16b:1, 16b:7, 16b:8. Read the parenthesis attributing a single teaching to Rabbi Shimon as an answer to the objection. Model two grounds for carrying a restriction over, common transmission or the possibility of the source case for a community. Restrict attention to original versus derived status, individual versus collective ownership, and whole animal versus limb or fetus. Any failed condition blocks substitution here. Consider an animal already permanently blemished. The continuation limits release here to permission to shear and work. Compare value dedication with substitution after redemption. -/
namespace Talmud.WhereTheStricterRuleChangesSides
open Catalog

def paragraph1 : List String := ["וכי", "דנין", "אפשר", "משאי", "אפשר", "(ר'", "שמעון", "בחד", "מקום", "גמיר", "להו)"]
def paragraph7 : List String := ["מתני׳", "חומר", "בקדשים", "מבתמורה", "וחומר", "בתמורה", "מבקדשים", "חומר", "בקדשים", "מבתמורה", "שהקדשים", "עושין", "תמורה", "ואין", "תמורה", "עושה", "תמורה", "הצבור", "והשותפין", "מקדישין", "אבל", "לא", "ממירין", "ומקדישין", "עוברין", "ואברים", "אבל", "לא", "ממירין"]
def paragraph8 : List String := ["חומר", "בתמורה", "מבקדשים", "שהקדושה", "חלה", "על", "בעלת", "מום", "קבוע", "ואין", "יוצא", "לחולין"]
def context16ap24 : List String := ["אמרת", "ילמד", "(אדם)", "סתום", "ממפורש", "מה", "מפורש", "ביחיד", "ולא", "בצבור", "אף", "בשכיפרו", "בעליה", "ושעיברה", "שנתה", "ביחיד", "דברים", "אמורים", "ולא", "בציבור"]
def context17ap1 : List String := ["לגזוז", "וליעבד", "ר'", "יוסי", "בר'", "יהודה", "אומר", "עשה", "שוגג", "כמזיד", "בתמורה", "ולא", "עשה", "שוגג", "כמזיד", "במוקדשין"]
def words : List String := paragraph1 ++ paragraph7 ++ paragraph8

def applies (common possible : Bool) := common || possible
def create (first single whole : Bool) := first && single && whole
def release (substitute redeemed : Bool) := redeemed && !substitute

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 3 = ["שמעון", "בחד", "מקום"]) else
  false

theorem theCommonTeaching (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context16ap24.drop 1).take 4 = ["ילמד", "(אדם)", "סתום", "ממפורש"] ∧
     (words.drop 0).take 5 = ["וכי", "דנין", "אפשר", "משאי", "אפשר"]) ∧
    (applies true p ≠ applies false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem originalFirst (o s w : Bool) :
    ((words.drop 28).take 6 = ["הצבור", "והשותפין", "מקדישין", "אבל", "לא", "ממירין"]) ∧
    (create o s w = false ↔ o = false ∨ s = false ∨ w = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> cases w <;> decide

theorem blemishedSubstitute (r : Bool) :
    ((context17ap1.drop 0).take 2 = ["לגזוז", "וליעבד"] ∧
     (words.drop 43).take 9 = ["שהקדושה", "חלה", "על", "בעלת", "מום", "קבוע", "ואין", "יוצא", "לחולין"]) ∧
    (release false r ≠ release true r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhereTheStricterRuleChangesSides
