import VerifiedTalmud.Catalog
/-! 60b:7–8. It is as if he did nothing: the order binds. The flags are Rabbi Yehuda’s view, under which the order binds only rites inside in white garments, and that the scooping counts as inside. Yes: what is done for the inside service counts as inside, so even on Rabbi Yehuda’s view the order binds the scooping. -/
namespace Talmud.ScoopingCountsAsInsideService
open Catalog

def paragraph7 : List String := ["אמר", "רבי", "חנינא", "קטורת", "שחפנה", "קודם", "שחיטתו", "של", "פר", "לא", "עשה", "ולא", "כלום", "כמאן", "דלא", "כר'", "יהודה", "דאי", "ר'", "יהודה", "האמר", "כי", "כתיבא", "חוקה", "בדברים", "הנעשים", "בבגדי", "לבן", "מבפנים", "הוא", "דכתיבא"]
def paragraph8 : List String := ["אפי'", "תימא", "ר'", "יהודה", "צורך", "פנים", "כפנים", "דמי", "תנן", "אם", "עד", "שלא", "גמר", "מתנות", "שבפנים", "נשפך", "הדם", "יביא", "דם", "אחר", "ויחזור", "ויזה", "בתחילה", "מבפנים", "ואם", "איתא", "יחזור", "ויחפון", "מבעי", "ליה"]

def words : List String := paragraph7 ++ paragraph8
abbrev orderBinds (yehuda countsAsInside : Bool) : Bool := !yehuda || countsAsInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "חנינא", "קטורת"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 3 = ["דלא", "כר'", "יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 10 = ["קטורת", "שחפנה", "קודם", "שחיטתו", "של", "פר", "לא", "עשה", "ולא", "כלום"]) ∧
    (orderBinds false i = true ∧ orderBinds true false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 4 = ["צורך", "פנים", "כפנים", "דמי"]) ∧
    (orderBinds true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScoopingCountsAsInsideService
