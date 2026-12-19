import VerifiedTalmud.Catalog
/-! 9a:1–2, 9a:5. In the account of Rabbi Yehoshua, assume each added measure disappears in turn. No finite amount poured raises the retained level above the initial amount. Of two donkey mothers only one is bearing for the first time. With two males a lamb goes to the priest. With one of each a lamb is set aside but retained. -/
namespace Talmud.TheWaterJarAndFirstbornDonkeys
open Catalog

def paragraph1 : List String := ["כי", "מטי", "לבי", "בליעי", "מלא", "כוזא", "דמיא", "מבי", "בליעי", "כד", "אתו", "אוקמינהו", "קמי", "קיסר", "חזנהו", "דהוו", "מעני", "א\"ל", "הני", "לאו", "נינהו", "שקל", "מעפרייהו", "ושדא", "עילוייהו", "אקשו", "לאפי", "מלכא", "אמר", "ליה", "כל", "דבעית", "עביד", "בהו"]
def paragraph2 : List String := ["אייתינהו", "מיא", "דאייתי", "מבי", "בליעי", "שדינהו", "בתיגדא", "אמר", "להו", "מליוה", "להו", "ואיזילו", "לכו", "מלו", "ושדו", "ביה", "קמאי", "קמאי", "ובלע", "להו", "מלו", "עד", "דשמיט", "כתפייהו", "ובלו", "להו", "ואזול:"]
def paragraph5 : List String := ["אחת", "ביכרה", "ואחת", "שלא", "ביכרה", "וילדה", "שני", "זכרים", "נותן", "טלה", "אחד", "לכהן", "זכר", "ונקבה", "מפריש", "טלה", "אחד", "לעצמו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph5
def context9ap1 : List String := ["כי", "מטי", "לבי", "בליעי", "מלא", "כוזא", "דמיא", "מבי", "בליעי", "כד", "אתו", "אוקמינהו", "קמי", "קיסר", "חזנהו", "דהוו", "מעני", "א\"ל", "הני", "לאו", "נינהו", "שקל", "מעפרייהו", "ושדא", "עילוייהו", "אקשו", "לאפי", "מלכא", "אמר", "ליה", "כל", "דבעית", "עביד", "בהו"]
def context8bp4 : List String := ["א\"ל", "קיסר", "לרבי", "יהושע", "בן", "חנניה", "נחש", "לכמה", "מיעבר", "ומוליד", "א\"ל", "לשב", "שני", "והא", "סבי", "דבי", "אתונא", "ארבעינהו", "ואוליד", "לתלת", "הנהו", "מיעברי", "הוו", "מעיקרא", "ד'", "[שנין]", "והא", "קמשמשי", "שמושי", "אינהו", "נמי", "משמשי", "כאדם"]
def context8bp21 : List String := ["איתינהו", "כל", "חד", "וחד", "כי", "חזי", "שיתין", "ביסתרקי", "אמר", "כולהו", "חבראי", "להכא", "אתו", "אמר", "ליה", "לספונא", "שרי", "ספינתך", "בהדי", "דקאתו", "שקל", "עפרא", "מעפרייהו"]
def retained (start poured : Nat) := start + poured - poured
def lambs (bothMale : Bool) := (1,if bothMale then 1 else 0)
def inPassage (p : Person) : Bool :=
  if p = «caesar1» then decide ((context9ap1.drop 12).take 2 = ["קמי", "קיסר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context8bp4.drop 2).take 4 = ["לרבי", "יהושע", "בן", "חנניה"]) else
  false

theorem unfillable (start n : Nat) :
    (inPassage «caesar1» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 5 = ["מלא", "כוזא", "דמיא", "מבי", "בליעי"] ∧
     (words.drop 50).take 4 = ["קמאי", "קמאי", "ובלע", "להו"]) ∧
    (((context8bp21.drop 20).take 3 = ["שקל", "עפרא", "מעפרייהו"]) ∧ (retained start n = start)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [retained]

theorem certainOrDoubtful  :
    ((words.drop 69).take 10 = ["נותן", "טלה", "אחד", "לכהן", "זכר", "ונקבה", "מפריש", "טלה", "אחד", "לעצמו"]) ∧
    (lambs true = (1,1) ∧ lambs false = (1,0)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWaterJarAndFirstbornDonkeys
