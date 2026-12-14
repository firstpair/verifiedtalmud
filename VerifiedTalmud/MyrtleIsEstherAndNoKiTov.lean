import VerifiedTalmud.Catalog
/-! 10b:23–25. The myrtle is Esther, called Hadassah; “for a name” is the reading of the Megilla; “an everlasting sign” is the days of Purim. One each. The flags mark that the thanksgiving is over the downfall of the wicked and that it is a thanksgiving. Because God does not rejoice at the downfall of the wicked, “for He is good” is left out there and kept elsewhere. Rabbi Yehoshua ben Levi raises the question from Deuteronomy 28:63. -/
namespace Talmud.MyrtleIsEstherAndNoKiTov
open Catalog

def paragraph23 : List String := ["יעלה", "הדס", "זו", "אסתר", "הצדקת", "שנקראת", "הדסה", "שנאמר", "(אסתר", "ב,", "ז)", "ויהי", "אומן", "את", "הדסה", "והיה", "לה'", "לשם", "זו", "מקרא", "מגילה", "לאות", "עולם", "לא", "יכרת", "אלו", "ימי", "פורים"]
def paragraph24 : List String := ["ר'", "יהושע", "בן", "לוי", "פתח", "לה", "פיתחא", "להאי", "פרשתא", "מהכא", "(דברים", "כח,", "סג)", "והיה", "כאשר", "שש", "ה'", "עליכם", "להיטיב", "אתכם", "כן", "ישיש", "להרע", "אתכם"]
def paragraph25 : List String := ["ומי", "חדי", "הקב\"ה", "במפלתן", "של", "רשעים", "והא", "כתיב", "(דברי", "הימים", "ב", "כ,", "כא)", "בצאת", "לפני", "החלוץ", "ואומרים", "הודו", "לה'", "כי", "לעולם", "חסדו", "וא\"ר", "יוחנן", "מפני", "מה", "לא", "נאמר", "כי", "טוב", "בהודאה", "זו", "לפי", "שאין", "הקב\"ה", "שמח", "במפלתן", "של", "רשעים"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev identified (myrtle name sign : Nat) : Nat := myrtle + name + sign
abbrev saysKiTov (wickedFall thanks : Bool) : Bool := thanks && !wickedFall

def inPassage (p : Person) : Bool :=
  if p = «esther» then decide ((words.drop 2).take 3 = ["זו", "אסתר", "הצדקת"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 29).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 75).take 3 = ["יוחנן", "מפני", "מה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «esther» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["יעלה", "הדס", "זו", "אסתר", "הצדקת"]) ∧
    (a = 1 → b = 1 → c = 1 → identified a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold identified
  omega

theorem consequence (t : Bool) :
    (inPassage «esther» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 76).take 8 = ["מפני", "מה", "לא", "נאמר", "כי", "טוב", "בהודאה", "זו"]) ∧
    (saysKiTov true t = false ∧ (saysKiTov false t = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MyrtleIsEstherAndNoKiTov
