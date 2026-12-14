import VerifiedTalmud.Catalog
/-! 9b:3–4. The flags mark knowledge of the sin before, knowledge after, and that it will become known eventually. The baraita resolves the dilemma: on Rabbi Yehuda’s view they atone even for a sin that will become known. The flags are as before. Rabbi Yehuda limits them to impurity that was known neither at the start nor at the end; any knowledge takes the case elsewhere. -/
namespace Talmud.SinThatWillBecomeKnown
open Catalog

def paragraph3 : List String := ["איבעיא", "להו", "כי", "אמר", "ר'", "יהודה", "על", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף", "הני", "מילי", "בחטא", "שאין", "סופו", "ליודע", "אבל", "חטא", "שסופו", "ליודע", "כמי", "שיש", "ידיעה", "בסוף", "דמי", "ושעיר", "הנעשה", "בחוץ", "ויוה\"כ", "מכפר", "או", "דלמא", "אפילו", "חטא", "שסופו", "ליודע", "השתא", "מיהא", "חטא", "שאין", "מכיר", "בו", "אלא", "ה'", "קרינא", "ביה"]
def paragraph4 : List String := ["ת\"ש", "דתניא", "על", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף", "וחטא", "שסופו", "ליודע", "שעירי", "הרגלים", "ושעירי", "ר\"ח", "מכפרים", "דברי", "ר\"י:"]

def words : List String := paragraph3 ++ paragraph4
abbrev goatAtones (knownBefore knownAfter eventuallyKnown : Bool) : Bool := !knownBefore && !knownAfter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 4 = ["כי", "אמר", "ר'", "יהודה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 60).take 5 = ["וחטא", "שסופו", "ליודע", "שעירי", "הרגלים"]) ∧
    (goatAtones false false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 8 = ["על", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף"]) ∧
    (goatAtones true a e = false ∧ goatAtones b true e = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases e <;> decide

end Talmud.SinThatWillBecomeKnown
