import VerifiedTalmud.Catalog
/-! 77b:2–3. The second flag marks the view that regret is used as an opening, which requires deliberation; Rav Naḥman does not hold it. Under his view the opening by regret needs examination, so sitting is required. He is not linked to a catalog entry because several patriarchs bear the name. -/
namespace Talmud.VowsDissolvedStanding
open Catalog

def paragraph2 : List String := ["אמר", "רבה", "אמר", "רב", "נחמן", "הלכה", "נשאלין", "נדרים", "עומד", "יחידי", "ובלילה", "ובשבת", "ובקרובים", "ואפי'", "היה", "להן", "פנאי", "מבעוד", "יום"]
def paragraph3 : List String := ["עומד", "והתניא", "ירד", "ר\"ג", "מן", "החמור", "ונתעטף", "וישב", "והתיר", "לו", "נדרו", "רבן", "גמליאל", "סבר", "פותחין", "בחרטה", "מיעקר", "נדר'", "בעינן", "ובעי", "עיוני", "אהכי", "ישב", "ורב", "נחמן", "סבר", "אין", "פותחין", "בחרטה", "ואפילו", "מעומד"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayDissolve (seated opensWithRegret : Bool) := seated || !opensWithRegret

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 4 = ["אמר", "רב", "נחמן", "הלכה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 5 = ["נשאלין", "נדרים", "עומד", "יחידי", "ובלילה"]) ∧
    (mayDissolve s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 30).take 5 = ["רבן", "גמליאל", "סבר", "פותחין", "בחרטה"]) ∧
    (mayDissolve s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VowsDissolvedStanding
