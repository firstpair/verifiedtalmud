import VerifiedTalmud.Catalog
/-! 41a:2–3. The bull of Yom Kippur is derived by an a fortiori inference from the bull of the anointed priest. The first flag marks a matter learned by juxtaposition, the second a teaching again by juxtaposition rather than a fortiori. Rav Pappa says the tanna of the school of Rabbi Yishmael holds that a matter learned by juxtaposition may in turn teach by an a fortiori inference; teaching again by juxtaposition is excluded (41a:6). -/
namespace Talmud.SchoolOfYishmaelOnDerivedTeachings
open Catalog

def paragraph2 : List String := ["ואתא", "ליה", "פר", "יוה\"כ", "(נמי)", "לאת", "בדם", "וטבילה", "מפר", "כהן", "משיח", "ואתי", "ליה", "שעיר", "יוה\"כ", "משעירי", "עבודת", "כוכבים", "מק\"ו"]
def paragraph3 : List String := ["וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בק\"ו", "אמר", "רב", "פפא", "קסבר", "תנא", "דבי", "רבי", "ישמעאל", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בק\"ו"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayTeach (learnedByHeqqesh teachesByHeqqesh : Bool) : Bool := !(learnedByHeqqesh && teachesByHeqqesh)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 26).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 4 = ["וטבילה", "מפר", "כהן", "משיח"]) ∧
    (mayTeach l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 29).take 10 = ["קסבר", "תנא", "דבי", "רבי", "ישמעאל", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד"]) ∧
    (mayTeach true false = true ∧ mayTeach true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SchoolOfYishmaelOnDerivedTeachings
