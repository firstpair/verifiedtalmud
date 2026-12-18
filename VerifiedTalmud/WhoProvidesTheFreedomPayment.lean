import VerifiedTalmud.Catalog
/-! 22b:6–7. Compare only the routes explicitly stated by Meir and the Sages. The flag indicates action by the enslaved person rather than another party. Keep the actor distinct from the owner of the funds. In the Sages’ stated route, the payment must use money belonging to others. -/
namespace Talmud.WhoProvidesTheFreedomPayment
open Catalog

def paragraph6 : List String := ["מתני׳", "עבד", "כנעני", "נקנה", "בכסף", "ובשטר", "ובחזקה", "וקונה", "את", "עצמו", "בכסף", "על", "ידי", "אחרים", "ובשטר", "על", "ידי", "עצמו", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "בכסף", "ע\"י", "עצמו", "ובשטר", "ע\"י", "אחרים", "ובלבד", "שיהא", "הכסף", "משל", "אחרים:"]
def paragraph7 : List String := ["גמ׳", "מנלן", "דכתיב", "(ויקרא", "כה,", "מו)", "והתנחלתם", "אותם", "לבניכם", "אחריכם", "לרשת", "אחוזה", "הקישן", "הכתוב", "לשדה", "אחוזה", "מה", "שדה", "אחוזה", "נקנה", "בכסף", "בשטר", "ובחזקה", "אף", "עבד", "כנעני", "נקנה", "בכסף", "בשטר", "ובחזקה"]

def words : List String := paragraph6 ++ paragraph7
inductive Medium1274 where
  | money | deed
  deriving DecidableEq
open Medium1274
abbrev self1274 (meir : Bool) (m : Medium1274) := match m with
  | money => !meir
  | deed => meir
abbrev payment1274 (selfPays fundsOfOthers : Bool) := selfPays && fundsOfOthers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 19).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (m : Medium1274) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 14 = ["וקונה", "את", "עצמו", "בכסף", "על", "ידי", "אחרים", "ובשטר", "על", "ידי", "עצמו", "דברי", "רבי", "מאיר"] ∧
     (words.drop 21).take 8 = ["וחכמים", "אומרים", "בכסף", "ע\"י", "עצמו", "ובשטר", "ע\"י", "אחרים"]) ∧
    (self1274 true m ≠ self1274 false m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 5 = ["ובלבד", "שיהא", "הכסף", "משל", "אחרים:"]) ∧
    (payment1274 (self1274 false money) o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhoProvidesTheFreedomPayment
