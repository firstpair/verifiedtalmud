import VerifiedTalmud.Catalog
/-! 71a:2–6. Rabbi Akiva says he must buy a path and the Sages say he need not; Rabbi Akiva concedes when he said “except these”. The flags select Rabbi Akiva’s view and mark the explicit exception. Yehuda ben Nekosa explained it before Rabbi; anyone the model marks as explaining is he. Rabbi is Rabbi Yehuda HaNasi. -/
namespace Talmud.AkivaOnTheSellerAndThePath
open Catalog

def paragraph2 : List String := ["מתני׳", "לא", "את", "הבור", "ולא", "את", "הגת", "ולא", "את", "השובך", "בין", "חרבין", "בין", "ישובין", "וצריך", "ליקח", "לו", "דרך", "דברי", "ר\"ע", "וחכמים", "אומרים", "אינו", "צריך"]
def paragraph3 : List String := ["ומודה", "ר\"ע", "בזמן", "שאמר", "לו", "חוץ", "מאלו", "שאינו", "צריך", "ליקח", "לו", "דרך", "מכרן", "לאחר", "ר\"ע", "אומר", "אינו", "צריך", "ליקח", "לו", "דרך", "וחכ\"א", "צריך", "ליקח", "לו", "דרך"]
def paragraph4 : List String := ["בד\"א", "במוכר", "אבל", "בנותן", "מתנה", "נותן", "את", "כולה", "האחין", "שחלקו", "זכו", "בשדה", "זכו", "בכולה", "המחזיק", "בנכסי", "הגר", "החזיק", "בשדה", "החזיק", "בכולה"]
def paragraph5 : List String := ["המקדיש", "את", "השדה", "הקדיש", "את", "כולה", "ר\"ש", "אומר", "המקדיש", "את", "השדה", "לא", "הקדיש", "אלא", "את", "החרוב", "המורכב", "ואת", "סדן", "השקמה:"]
def paragraph6 : List String := ["גמ׳", "מאי", "שנא", "מכר", "ומאי", "שנא", "מתנה", "פירש", "יהודה", "בן", "נקוסא", "לפני", "רבי", "זה", "פירש", "וזה", "לא", "פירש"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev buysPath (akivaView exceptThese : Bool) : Bool := akivaView && !exceptThese
abbrev explained (p : Person) : Bool := decide (p = «rabbi-yehuda-b-nekosa»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 18).take 2 = ["דברי", "ר\"ע"]) else
  if p = «rabbi-yehuda-b-nekosa» then decide ((words.drop 99).take 3 = ["יהודה", "בן", "נקוסא"]) else
  if p = «rabi» then decide ((words.drop 102).take 2 = ["לפני", "רבי"]) else
  false

theorem textualCase (a e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehuda-b-nekosa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 14).take 4 = ["וצריך", "ליקח", "לו", "דרך"]) ∧
    (buysPath true false = true ∧ buysPath false e = false ∧ buysPath a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehuda-b-nekosa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 98).take 6 = ["פירש", "יהודה", "בן", "נקוסא", "לפני", "רבי"]) ∧
    (∀ p : Person, explained p = true → p = «rabbi-yehuda-b-nekosa») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.AkivaOnTheSellerAndThePath
