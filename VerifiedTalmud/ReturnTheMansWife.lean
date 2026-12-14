import VerifiedTalmud.Catalog
/-! 92a:7–9. The first flag marks a prophet’s wife, the second Rabbi Yonatan’s reading. Read alone, the verse suggests only a prophet’s wife must be returned. Return the man’s wife in any case; “he is a prophet” answers Abimelech’s plea that he acted in innocence. Rabbi Yonatan is not linked: the catalog holds both rabbi-yonatan and rabbi-yonatan-b-elazar. -/
namespace Talmud.ReturnTheMansWife
open Catalog

def paragraph7 : List String := ["גמ׳", "ת\"ר", "כל", "אלו", "שאמרו", "דמי", "בושתו", "אבל", "צערו", "אפי'", "הביא", "כל", "אילי", "נביות", "שבעולם", "אין", "נמחל", "לו", "עד", "שיבקש", "ממנו", "שנאמר", "(בראשית", "כ,", "ז)", "השב", "אשת", "האיש", "כי", "נביא", "הוא", "ויתפלל", "בעדך"]
def paragraph8 : List String := ["דאשת", "נביא", "בעי", "אהדורי", "אשת", "אחר", "לא", "בעי", "אהדורי"]
def paragraph9 : List String := ["אמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "השב", "אשת", "האיש", "מכל", "מקום", "ודקא", "אמרת", "(בראשית", "כ,", "ד)", "הגוי", "גם", "צדיק", "תהרוג", "הלא", "הוא", "אמר", "לי", "אחותי", "היא", "והיא", "גם", "היא", "אמרה", "אחי", "הוא", "נביא", "הוא", "וכבר", "לימד", "אכסנאי", "שבא", "לעיר", "על", "עסקי", "אכילה", "ושתיה", "שואלין", "אותו", "או", "על", "עסקי", "אשתו", "שואלין", "אותו", "אשתך", "היא", "אחותך", "היא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev mustReturn (prophetsWife followsYonatan : Bool) := prophetsWife || followsYonatan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 44).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 33).take 4 = ["דאשת", "נביא", "בעי", "אהדורי"]) ∧
    (mustReturn true y = true ∧ mustReturn false false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 50).take 5 = ["השב", "אשת", "האיש", "מכל", "מקום"]) ∧
    (mustReturn p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ReturnTheMansWife
