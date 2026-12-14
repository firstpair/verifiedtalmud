import VerifiedTalmud.Catalog
/-! 67b:1–2. Severity 2 marks idolatry, 1 a way of the Amorites, 0 neither. For Rabbi Yehuda (the Tanna, Rabbi Yehuda bar Il’ai) gad is a term of idolatry, “who set a table for Gad”. That is a way of the Amorites, but no term of idolatry is involved. -/
namespace Talmud.GadGaddiAndTheAmorites
open Catalog

def paragraph1 : List String := ["האומר", "גד", "גדי", "וסנוק", "לא", "אשכי", "ובושכי", "יש", "בו", "משום", "דרכי", "האמורי", "ר'", "יהודה", "אומר", "גד", "אינו", "אלא", "לשון", "ע\"ז", "שנאמר", "(ישעיהו", "סה,", "יא)", "העורכים", "לגד", "שלחן"]
def paragraph2 : List String := ["הוא", "בשמה", "והיא", "בשמו", "יש", "בו", "משום", "דרכי", "האמורי"]

def words : List String := paragraph1 ++ paragraph2
abbrev severity (amorite idolatryTerm : Bool) : Nat := if idolatryTerm then 2 else if amorite then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 7 = ["ר'", "יהודה", "אומר", "גד", "אינו", "אלא", "לשון"]) ∧
    (severity a true = 2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 9 = ["הוא", "בשמה", "והיא", "בשמו", "יש", "בו", "משום", "דרכי", "האמורי"]) ∧
    (severity true false = 1 ∧ severity false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GadGaddiAndTheAmorites
