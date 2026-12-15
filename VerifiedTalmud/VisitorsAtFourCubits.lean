import VerifiedTalmud.Catalog
/-! 68a:1–3. First flag: a prohibition carrying stoning is pending (the Shabbat lamp and food before nightfall); second: they are busy with a rabbinic prohibition (removing phylacteries). Attending to the lesser matter while the graver one waits is misplaced. The number counts cubits; the flag marks an ostracized person. They sat four cubits away, the distance kept from one who is ostracized. Rabbi Yehoshua is the Tanna Rabbi Yehoshua ben Ḥananya, teacher of Rabbi Akiva, and Hyrcanus is Rabbi Eliezer’s son. -/
namespace Talmud.VisitorsAtFourCubits
open Catalog

def paragraph1 : List String := ["והא", "ר'", "עקיבא", "מר'", "יהושע", "גמיר", "לה", "והתניא", "כשחלה", "ר'", "אליעזר", "נכנסו", "ר'", "עקיבא", "וחביריו", "לבקרו", "הוא", "יושב", "בקינוף", "שלו", "והן", "יושבין", "בטרקלין", "שלו"]
def paragraph2 : List String := ["ואותו", "היום", "ע\"ש", "היה", "ונכנס", "הורקנוס", "בנו", "לחלוץ", "תפליו", "גער", "בו", "ויצא", "בנזיפה", "אמר", "להן", "לחביריו", "כמדומה", "אני", "שדעתו", "של", "אבא", "נטרפה", "אמר", "להן", "דעתו", "ודעת", "אמו", "נטרפה", "היאך", "מניחין", "איסור", "סקילה", "ועוסקין", "באיסור", "שבות"]
def paragraph3 : List String := ["כיון", "שראו", "חכמים", "שדעתו", "מיושבת", "עליו", "נכנסו", "וישבו", "לפניו", "מרחוק", "ד'", "אמות"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev misplaced (stoningPending handlingShevut : Bool) : Bool := stoningPending && handlingShevut
abbrev mayApproach (cubits : Nat) (ostracized : Bool) : Bool := !ostracized || decide (cubits ≥ 4)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 1 = ["אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["עקיבא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 1 = ["יהושע"]) else
  if p = «horkenos» then decide ((words.drop 29).take 1 = ["הורקנוס"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «horkenos» = true ∧
     (words.drop 52).take 7 = ["היאך", "מניחין", "איסור", "סקילה", "ועוסקין", "באיסור", "שבות"]) ∧
    (misplaced true true = true ∧ misplaced false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «horkenos» = true ∧
     (words.drop 65).take 4 = ["נכנסו", "וישבו", "לפניו", "מרחוק"]) ∧
    (mayApproach 4 true = true ∧ mayApproach 3 true = false ∧ mayApproach 0 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VisitorsAtFourCubits
