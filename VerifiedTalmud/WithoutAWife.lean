import VerifiedTalmud.Catalog
/-! 62b:13–16. Rabbi Tanḥum, citing Rabbi Ḥanilai (no catalog entry, left unnamed), lists joy, blessing and good; in the West they add Torah and a wall; Rava bar Ulla adds peace. The first flag marks a man who knows his wife fears Heaven and the second that he visits her. Whoever knows it and does not visit her is called a sinner; the speaker, Rabbi Yehoshua ben Levi, is abbreviated and left unnamed. -/
namespace Talmud.WithoutAWife
open Catalog

def paragraph13 : List String := ["אמר", "רבי", "תנחום", "א\"ר", "חנילאי", "כל", "אדם", "שאין", "לו", "אשה", "שרוי", "בלא", "שמחה", "בלא", "ברכה", "בלא", "טובה", "בלא", "שמחה", "דכתיב", "(דברים", "יד,", "כו)", "ושמחת", "אתה", "וביתך", "בלא", "ברכה", "דכתיב", "(יחזקאל", "מד,", "ל)", "להניח", "ברכה", "אל", "ביתך", "בלא", "טובה", "דכתיב", "(בראשית", "ב,", "יח)", "לא", "טוב", "היות", "האדם", "לבדו"]
def paragraph14 : List String := ["במערבא", "אמרי", "בלא", "תורה", "בלא", "חומה", "בלא", "תורה", "דכתיב", "(איוב", "ו,", "יג)", "האם", "אין", "עזרתי", "בי", "ותושיה", "נדחה", "ממני", "בלא", "חומה", "דכתיב", "(ירמיהו", "לא,", "כב)", "נקבה", "תסובב", "גבר"]
def paragraph15 : List String := ["רבא", "בר", "עולא", "אמר", "בלא", "שלום", "דכתיב", "(איוב", "ה,", "כד)", "וידעת", "כי", "שלום", "אהלך", "ופקדת", "נוך", "ולא", "תחטא"]
def paragraph16 : List String := ["אמר", "ריב\"ל", "כל", "היודע", "באשתו", "שהיא", "יראת", "שמים", "ואינו", "פוקדה", "נקרא", "חוטא", "שנאמר", "וידעת", "כי", "שלום", "אהלך", "וגו'", "ואמר", "ריב\"ל", "חייב", "אדם", "לפקוד", "את", "אשתו", "בשעה", "שהוא", "יוצא", "לדרך", "שנא'", "וידעת", "כי", "שלום", "אהלך", "וגו'"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev lacks (babylon west ravaBarUlla : Nat) : Nat := babylon + west + ravaBarUlla
abbrev sinner (knowsSheFearsHeaven visits : Bool) := knowsSheFearsHeaven && !visits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanchum» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "תנחום"]) else
  if p = «rava-bar-ulla» then decide ((words.drop 75).take 4 = ["רבא", "בר", "עולא", "אמר"]) else
  false

theorem textualCase (b w r : Nat) :
    (inPassage «rabbi-tanchum» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     (words.drop 10).take 7 = ["שרוי", "בלא", "שמחה", "בלא", "ברכה", "בלא", "טובה"]) ∧
    (lacks 3 2 1 = 6 ∧ lacks b w r = b + w + r) := by
  refine ⟨by decide, ?_⟩
  unfold lacks
  omega

theorem consequence (v : Bool) :
    (inPassage «rabbi-tanchum» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     (words.drop 103).take 2 = ["נקרא", "חוטא"]) ∧
    (sinner true v = !v ∧ sinner false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.WithoutAWife
