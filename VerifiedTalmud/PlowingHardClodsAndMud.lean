import VerifiedTalmud.Catalog
/-! 47b:2–5. The flags mark soil fit for covering the blood of a bird and soil fit for sowing. He sets the case in hard clods, which are not fit for covering, so the “since” does not exempt; soil fit for covering would exempt. He sets the case in mud, which cannot cover blood, and answers that moist mud is fit for sowing, so the plower is liable; ground fit neither for covering nor sowing gives no liability for plowing. -/
namespace Talmud.PlowingHardClodsAndMud
open Catalog

def paragraph2 : List String := ["א\"ר", "פפא", "בר", "שמואל", "באבנים", "מקורזלות"]
def paragraph3 : List String := ["ראויות", "לכותשן", "וכתישה", "ביום", "טוב", "מי", "שרי", "ראויות", "לכותשן", "כלאחר", "יד", "בצונמא"]
def paragraph4 : List String := ["צונמא", "בר", "זריעה", "צונמא", "מלמעלה", "ועפר", "תיחוח", "מלמטה", "ותיפוק", "ליה", "משום", "עפר", "תיחוח"]
def paragraph5 : List String := ["אלא", "אמר", "מר", "בר", "רב", "אשי", "בטינא", "וטינא", "בר", "זריעה", "הוא", "במתונתא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev liableDespiteSince (fitForCovering fitForSowing : Bool) : Bool := !fitForCovering && fitForSowing

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa-b-shmuel» then decide ((words.drop 0).take 4 = ["א\"ר", "פפא", "בר", "שמואל"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 32).take 5 = ["אמר", "מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa-b-shmuel» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 4).take 2 = ["באבנים", "מקורזלות"]) ∧
    (liableDespiteSince true s = false ∧ liableDespiteSince false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa-b-shmuel» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 37).take 5 = ["בטינא", "וטינא", "בר", "זריעה", "הוא"]) ∧
    (liableDespiteSince false true = true ∧ liableDespiteSince c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PlowingHardClodsAndMud
