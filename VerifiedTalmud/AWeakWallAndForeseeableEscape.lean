import VerifiedTalmud.Catalog
/-! 56a:1, 56a:4, 56a:5–6, 56a:7, 56a:20, 56a:23, 56a:24. Restrict attention to direct property damage to the wall. The sound wall raises a human claim, whereas the failing wall is taken here as already due to fall. Within the two proposed cases suppose the beneficiary received the money. A hirer who enriched himself already owes repayment, leaving the case of hiring for another in the list. Compare one or two witnesses. The objection treats the duty of a pair as explicit, so restricting to a positive number below the pair threshold leaves one. Assume using the purification water or the heifer for work supplies at least one case distinct from the four already given. Even grouping the two examples suffices. For initial negligence, vary only the rule for an unexpected ending. Opposite verdicts arise exactly when the final event counts as unexpected. Rabba’s teaching is reassigned to the heat case. Every means of escape is treated as foreseeable, leaving liability independent of the disputed rule for a mixed sequence. Contrast continuing control with the new mishna clause. Actual removal places the sheep in the bandits’ control, cutting off the former keeper’s exposure for later acts in this comparison. -/
namespace Talmud.AWeakWallAndForeseeableEscape
open Catalog

def paragraph1 : List String := ["בכותל", "רעוע"]
def paragraph4 : List String := ["אמר", "מר", "השוכר", "עדי", "שקר", "ה\"ד", "אילימא", "לנפשיה", "ממונא", "בעי", "שלומי", "ובדיני", "אדם", "נמי", "ניחייב", "אלא", "לחבריה"]
def paragraph5 : List String := ["והיודע", "עדות", "לחבירו", "ואינו", "מעיד", "לו", "במאי", "עסקינן", "אילימא", "בבי", "תרי", "פשיטא", "דאורייתא", "הוא", "(ויקרא", "ה,", "א)", "אם", "לא", "יגיד", "ונשא", "עונו"]
def paragraph6 : List String := ["אלא", "בחד"]
def paragraph7 : List String := ["ותו", "ליכא", "והאיכא", "(סימן", "העושה", "בסם", "ושליח", "חבירו", "נשבר)", "העושה", "מלאכה", "במי", "חטאת", "ובפרת", "חטאת", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"]
def paragraph20 : List String := ["הניחא", "למ\"ד", "תחילתו", "בפשיעה", "וסופו", "באונס", "פטור", "אלא", "למ\"ד", "תחילתו", "בפשיעה", "וסופו", "באונס", "חייב", "מאי", "איכא", "למימר"]
def paragraph23 : List String := ["מ\"ט", "דאמר", "ליה", "מידע", "ידעת", "דכיון", "דשבקתה", "בחמה", "כל", "טצדקא", "דאית", "לה", "למיעבד", "עבדא", "ונפקא:"]
def paragraph24 : List String := ["הוציאוה", "לסטים", "לסטים", "חייבין:"]
def context55bp19 : List String := ["תניא", "אמר", "ר'", "יהושע", "ארבעה", "דברים", "העושה", "אותן", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים", "ואלו", "הן", "הפורץ", "גדר", "בפני", "בהמת", "חבירו", "והכופף", "קמתו", "של", "חבירו", "בפני", "הדליקה", "והשוכר", "עדי", "שקר", "להעיד", "והיודע", "עדות", "לחבירו", "ואינו", "מעיד", "לו:"]
def context55bp20 : List String := ["אמר", "מר", "הפורץ", "גדר", "בפני", "בהמת", "חבירו", "ה\"ד", "אילימא", "בכותל", "בריא", "בדיני", "אדם", "נמי", "ניחייב", "אלא"]
def context56ap21 : List String := ["אלא", "מתני'", "בכותל", "בריא", "ואפילו", "לא", "חתרה", "וכי", "איתמר", "דרבה", "אסיפא", "איתמר", "הניחה", "בחמה", "או", "שמסרה", "לחרש", "שוטה", "וקטן", "ויצתה", "והזיקה", "חייב", "אמר", "רבה", "ואפי'", "חתרה"]
def context56ap19 : List String := ["אבל", "לא", "חתרה", "מאי", "חייב", "היכי", "דמי", "אילימא", "בכותל", "בריא", "כי", "לא", "חתרה", "אמאי", "חייב", "מאי", "ה\"ל", "למעבד", "אלא", "בכותל", "רעוע", "כי", "חתרה", "אמאי", "פטור", "תחלתו", "בפשיעה", "וסופו", "באונס", "הוא"]
def context56ap22 : List String := ["לא", "מבעיא", "היכא", "דלא", "חתרה", "דכולה", "בפשיעה", "הוא", "אלא", "אפי'", "חתרה", "נמי", "מהו", "דתימא", "הויא", "לה", "תחילתו", "בפשיעה", "וסופו", "באונס", "קמ\"ל", "דכולה", "פשיעה", "היא"]
def context56bp1 : List String := ["פשיטא", "כיון", "דאפקוה", "קיימא", "לה", "ברשותייהו", "לכל", "מילי"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph20 ++ paragraph23 ++ paragraph24

def humanClaim (sound : Bool) := sound
def fourOnly (n : Nat) := n ≤ 4
def liable (initial unexpected mixedRule : Bool) := initial && (!unexpected || mixedRule)
def scopeOfOwner (taken sun : Bool) := !taken && sun

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context55bp19.drop 1).take 3 = ["אמר", "ר'", "יהושע"]) else
  if p = «rabbah-b-nachmani» then decide ((context56ap21.drop 22).take 2 = ["אמר", "רבה"]) else
  false

theorem fence :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context55bp20.drop 8).take 7 = ["אילימא", "בכותל", "בריא", "בדיני", "אדם", "נמי", "ניחייב"] ∧
     (context55bp19.drop 4).take 10 = ["ארבעה", "דברים", "העושה", "אותן", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"] ∧
     (words.drop 0).take 2 = ["בכותל", "רעוע"]) ∧
    (humanClaim true = true ∧ humanClaim false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem hire (selfBenefit : Bool) :
    ((context55bp19.drop 4).take 10 = ["ארבעה", "דברים", "העושה", "אותן", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"] ∧
     (words.drop 4).take 3 = ["השוכר", "עדי", "שקר"] ∧
     (words.drop 8).take 5 = ["אילימא", "לנפשיה", "ממונא", "בעי", "שלומי"] ∧
     (words.drop 17).take 2 = ["אלא", "לחבריה"]) ∧
    ((humanClaim selfBenefit = false ↔ selfBenefit = false) ∧ humanClaim true = true) := by
  refine ⟨by decide, ?_⟩
  cases selfBenefit <;> decide

theorem testimony (n : Nat) :
    ((context55bp19.drop 4).take 10 = ["ארבעה", "דברים", "העושה", "אותן", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"] ∧
     (words.drop 27).take 6 = ["אילימא", "בבי", "תרי", "פשיטא", "דאורייתא", "הוא"] ∧
     (words.drop 41).take 2 = ["אלא", "בחד"]) ∧
    (0 < n → n ≤ 2 → (¬ 2 ≤ n ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem beyondFour (extra : Nat) :
    ((context55bp19.drop 4).take 10 = ["ארבעה", "דברים", "העושה", "אותן", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"] ∧
     (words.drop 43).take 2 = ["ותו", "ליכא"] ∧
     (words.drop 52).take 6 = ["העושה", "מלאכה", "במי", "חטאת", "ובפרת", "חטאת"]) ∧
    (0 < extra → ¬ fourOnly (4 + extra)) := by
  refine ⟨by decide, ?_⟩
  unfold fourOnly
  omega

theorem mixed (unforeseen : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context56ap19.drop 25).take 5 = ["תחלתו", "בפשיעה", "וסופו", "באונס", "הוא"] ∧
     (words.drop 66).take 5 = ["תחילתו", "בפשיעה", "וסופו", "באונס", "פטור"] ∧
     (words.drop 75).take 6 = ["וסופו", "באונס", "חייב", "מאי", "איכא", "למימר"]) ∧
    (liable true unforeseen true ≠ liable true unforeseen false ↔ unforeseen = true) := by
  refine ⟨by decide, ?_⟩
  cases unforeseen <;> decide

theorem heat (mixed : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context56ap22.drop 20).take 4 = ["קמ\"ל", "דכולה", "פשיעה", "היא"] ∧
     (words.drop 86).take 10 = ["דכיון", "דשבקתה", "בחמה", "כל", "טצדקא", "דאית", "לה", "למיעבד", "עבדא", "ונפקא:"]) ∧
    (liable true false mixed = true ∧ liable true false mixed = liable true false (!mixed)) := by
  refine ⟨by decide, ?_⟩
  cases mixed <;> decide

theorem bandits (sun : Bool) :
    ((context56bp1.drop 1).take 7 = ["כיון", "דאפקוה", "קיימא", "לה", "ברשותייהו", "לכל", "מילי"] ∧
     (words.drop 96).take 4 = ["הוציאוה", "לסטים", "לסטים", "חייבין:"]) ∧
    (scopeOfOwner true sun = false ∧ scopeOfOwner false sun = sun) := by
  refine ⟨by decide, ?_⟩
  cases sun <;> decide

end Talmud.AWeakWallAndForeseeableEscape
