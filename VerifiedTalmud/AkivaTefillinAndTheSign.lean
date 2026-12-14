import VerifiedTalmud.Catalog
/-! 96a:10. On an ordinary day that is a time for tefillin they are required; the first flag marks a day that is itself a sign. Tefillin are needed only where a sign is needed; days that are themselves a sign are excluded whatever else holds. -/
namespace Talmud.AkivaTefillinAndTheSign
open Catalog

def words : List String := ["וסבר", "רבי", "עקיבא", "שבת", "זמן", "תפילין", "הוא", "והתניא", "ר\"ע", "אומר", "יכול", "יניח", "אדם", "תפילין", "בשבתות", "וימים", "טובים", "ת\"ל", "(שמות", "יג,", "ט)", "והיה", "לך", "לאות", "על", "ידך", "מי", "שצריכין", "אות", "יצאו", "אלו", "שהן", "גופן", "אות"]

abbrev tefillinRequired (dayIsSign tefillinTime : Bool) := !dayIsSign && tefillinTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["וסבר", "רבי", "עקיבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 7 = ["יכול", "יניח", "אדם", "תפילין", "בשבתות", "וימים", "טובים"]) ∧
    (tefillinRequired false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 26).take 8 = ["מי", "שצריכין", "אות", "יצאו", "אלו", "שהן", "גופן", "אות"]) ∧
    (tefillinRequired true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AkivaTefillinAndTheSign
