import VerifiedTalmud.Catalog
/-! 46a:5–7. The first flag says the verse is written after the waving. Rabbi Yehuda bar Ḥanina, who raises the point, has no catalog entry. On that reading the verse speaks from the outset, so its place after the waving proves nothing. -/
namespace Talmud.VerseAfterTheWaving
open Catalog

def paragraph5 : List String := ["א\"ל", "ר'", "יהודה", "בר", "חנינא", "לרב", "הונא", "בריה", "דרב", "יהושע", "והא", "כי", "כתיב", "(ויקרא", "כג,", "כ)", "קודש", "יהיו", "לה'", "לכהן", "בתר", "תנופה", "כתיב", "ופליגי", "בן", "ננס", "ור'", "עקיבא"]
def paragraph6 : List String := ["וליטעמיך", "בתר", "תנופה", "ולא", "בתר", "שחיטה"]
def paragraph7 : List String := ["אלא", "מאי", "אית", "לך", "למימרא", "מעיקרא", "קאי", "ומאי", "קדש", "יהיו", "לה'", "לכהן", "דבר", "שסופו", "לכהן", "הכא", "נמי", "דבר", "שסופו", "לכהן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev provesWavingBinds (verseAfterWaving readAsFinalDestination : Bool) := verseAfterWaving && !readAsFinalDestination

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 5).take 5 = ["לרב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 24).take 2 = ["בן", "ננס"]) else
  if p = «rabbi-akiva» then decide ((words.drop 27).take 1 = ["עקיבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 3 = ["בתר", "תנופה", "כתיב"]) ∧
    (provesWavingBinds true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 46).take 3 = ["דבר", "שסופו", "לכהן"]) ∧
    (provesWavingBinds v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.VerseAfterTheWaving
