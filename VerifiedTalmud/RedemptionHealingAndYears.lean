import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17b:13–15. The flags record war and that it comes before the Messiah; the war of the seventh year is itself the start of redemption. Healing is eighth because circumcision is on the eighth day; Rabbi Alexandri explains the ninth for years. -/
namespace Talmud.RedemptionHealingAndYears
open Catalog

def paragraph13 : List String := ["ומה", "ראו", "לומר", "גאולה", "בשביעית", "אמר", "רבא", "מתוך", "שעתידין", "ליגאל", "בשביעית", "לפיכך", "קבעוה", "בשביעית", "והאמר", "מר", "בששית", "קולות", "בשביעית", "מלחמות", "במוצאי", "שביעית", "בן", "דוד", "בא", "מלחמה", "נמי", "אתחלתא", "דגאולה", "היא"]
def paragraph14 : List String := ["ומה", "ראו", "לומר", "רפואה", "בשמינית", "אמר", "רבי", "אחא", "מתוך", "שנתנה", "מילה", "בשמינית", "שצריכה", "רפואה", "לפיכך", "קבעוה", "בשמינית"]
def paragraph15 : List String := ["ומה", "ראו", "לומר", "ברכת", "השנים", "בתשיעית", "אמר", "רבי", "אלכסנדרי", "כנגד", "מפקיעי", "שערים", "דכתיב", "(תהלים", "י,", "טו)", "שבור", "זרוע", "רשע", "ודוד", "כי", "אמרה", "בתשיעית", "אמרה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev partOfRedemption (war beforeMessiah : Bool) := war && beforeMessiah
abbrev slot (base k : Nat) : Nat := base + k

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 3 = ["אמר", "רבא", "מתוך"]) else
  if p = «rabbi-alexandri» then decide ((words.drop 53).take 4 = ["אמר", "רבי", "אלכסנדרי", "כנגד"]) else
  if p = «king-david» then decide ((words.drop 66).take 3 = ["ודוד", "כי", "אמרה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-aha-healing-eighth» then decide ((paragraph14.drop 6).take 2 = ["רבי", "אחא"]) else
  false

theorem textualCase (w b : Bool) :
    (participant «rabbi-aha-healing-eighth» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabbi-alexandri» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 25).take 5 = ["מלחמה", "נמי", "אתחלתא", "דגאולה", "היא"]) ∧
    (partOfRedemption w b = true ↔ w = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem consequence (r : Nat) :
    (participant «rabbi-aha-healing-eighth» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabbi-alexandri» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 38).take 4 = ["מתוך", "שנתנה", "מילה", "בשמינית"]) ∧
    (r = 7 → slot r 1 = 8 ∧ slot r 2 = 9)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold slot
  omega

end Talmud.RedemptionHealingAndYears
