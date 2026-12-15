import VerifiedTalmud.Catalog
/-! 101b:10–11. The first flag marks seeing that Israel’s savior would be struck through water, the second knowing it meant the waters of Meribah. Rabbi Ḥama son of Rabbi Ḥanina says they saw the first and did not know the second, so they erred. The first flag marks eradication in this world, the second destruction in the World-to-Come. The verse on the house of Jeroboam has both, so he is excluded from both. -/
namespace Talmud.PharaohsAstrologersAndJeroboam
open Catalog

def paragraph10 : List String := ["איצטגניני", "פרעה", "דאמר", "רבי", "חמא", "ברבי", "חנינא", "מאי", "דכתיב", "(במדבר", "כ,", "יג)", "המה", "מי", "מריבה", "המה", "שראו", "איצטגניני", "פרעה", "וטעו", "ראו", "שמושיען", "של", "ישראל", "במים", "הוא", "לוקה", "אמר", "(שמות", "א,", "כב)", "כל", "הבן", "הילוד", "היאורה", "תשליכוהו", "והן", "לא", "ידעו", "שעל", "עסקי", "מי", "מריבה", "לוקה"]
def paragraph11 : List String := ["ומנא", "לן", "דלא", "אתי", "לעלמא", "דאתי", "דכתיב", "(מלכים", "א", "יג,", "לד)", "ויהי", "בדבר", "הזה", "לחטאת", "בית", "ירבעם", "ולהכחיד", "ולהשמיד", "מעל", "פני", "אדמה", "להכחיד", "בעולם", "הזה", "ולהשמיד", "לעולם", "הבא"]

def words : List String := paragraph10 ++ paragraph11
abbrev erred (sawWater knewMeribah : Bool) : Bool := sawWater && !knewMeribah
abbrev excluded (thisWorld worldToCome : Bool) : Bool := thisWorld && worldToCome

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 3).take 4 = ["רבי", "חמא", "ברבי", "חנינא"]) else
  if p = «pharaoh» then decide ((words.drop 1).take 1 = ["פרעה"]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 60).take 1 = ["ירבעם"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 20).take 7 = ["ראו", "שמושיען", "של", "ישראל", "במים", "הוא", "לוקה"]) ∧
    (erred true k = !k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 66).take 6 = ["להכחיד", "בעולם", "הזה", "ולהשמיד", "לעולם", "הבא"]) ∧
    (excluded true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PharaohsAstrologersAndJeroboam
