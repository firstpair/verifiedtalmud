import VerifiedTalmud.Catalog
/-! 14a:1–2, 14a:3–4, 14a:5, 14a:8–9. For a prior permanent blemish, ordinary redemption restores the listed common uses. In the separate question of redemption after death, exclude the two exceptional categories. In the stated sequence a later permanent blemish does not undo the initial inherent sanctity. Both the temporary-first and dedication-first classes retain restrictions on work and shearing even after redemption. Before redemption neither class incurs these ordinary obligations. In the parallel discussion of work and shearing the proposed support for Rabbi Eliezer is limited by the possibility of confusion with altar sanctity. For a prior permanent blemish hold conception fixed and vary birth. The next side asks a further question about redeeming offspring born earlier without a blemish, separate from their initial restriction. -/
namespace Talmud.TheBlemishBeforeTheDedication
open Catalog

def paragraph1 : List String := ["מתני׳", "כל", "הקדשים", "שקדם", "מום", "קבוע", "להקדשן", "ונפדו", "חייבין", "בבכורה", "ובמתנות", "ויוצאין", "לחולין", "ליגזז", "וליעבד", "ולדן", "וחלבן", "מותר", "לאחר", "פדיונן"]
def paragraph2 : List String := ["והשוחטן", "בחוץ", "פטור", "ואין", "עושין", "תמורה", "ואם", "מתו", "יפדו", "חוץ", "מן", "הבכור", "ומן", "המעשר"]
def paragraph3 : List String := ["וכל", "שקדם", "הקדשן", "את", "מומן", "או", "מום", "עובר", "להקדשן", "ולאחר", "מכאן", "נולד", "להן", "מום", "קבוע", "להקדשן", "ונפדו", "פטורין", "מן", "הבכורה", "ומן", "המתנות", "ואינן", "יוצאין", "לחולין", "ליגזז", "וליעבד"]
def paragraph4 : List String := ["ולדן", "וחלבן", "אסור", "לאחר", "פדיונן", "והשוחטן", "בחוץ", "חייב", "ועושין", "תמורה", "ואם", "מתו", "יקברו:"]
def paragraph5 : List String := ["גמ׳", "טעמא", "דנפדו", "הא", "לא", "נפדו", "פטורין", "מן", "הבכורה", "ומן", "המתנות", "קסבר", "קדושת", "דמים", "מדחה", "מן", "הבכורה", "ומן", "המתנות:"]
def paragraph8 : List String := ["ולדן", "וחלבן", "מותר", "כו':", "היכי", "דמי", "אילימא", "דאיעבר", "ואתיליד", "לאחר", "פדיונן", "פשיטא", "חולין", "נינהו", "אלא", "דאיעבר", "לפני", "פדיונן", "ואתיליד", "לאחר", "פדיונן"]
def paragraph9 : List String := ["הא", "לפני", "פדיונן", "אסירי"]
def context14ap6 : List String := ["ויוצאין", "לחולין", "וכו':", "טעמא", "דנפדו", "הא", "לא", "נפדו", "אסירי", "בגיזה", "ועבודה", "מסייע", "ליה", "לרבי", "אליעזר", "דאמר", "קדשי", "בדק", "הבית", "אסורין", "בגיזה", "ועבודה"]
def context14ap7 : List String := ["אמרי", "לא", "קדושת", "דמים", "למזבח", "הוא", "דמיחלפא", "בקדושת", "הגוף", "למזבח", "גזרו", "בהו", "רבנן", "אבל", "קדשי", "בדק", "הבית", "לא:"]
def context14bp1 : List String := ["נפדין", "תמימים", "או", "אין", "נפדין", "תמימין"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph8 ++ paragraph9

inductive Timing where
  | permanentFirst | temporaryFirst | dedicatedFirst
  deriving DecidableEq
def valueOnly (t : Timing) := decide (t = .permanentFirst)
def released (t : Timing) (redeemed : Bool) := valueOnly t && redeemed
def mayRedeemDead (t : Timing) (exceptional : Bool) := valueOnly t && !exceptional
def freeYoung (t : Timing) (bornAfter : Bool) := valueOnly t && bornAfter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context14ap6.drop 13).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem early (exceptional : Bool) :
    ((words.drop 3).take 8 = ["שקדם", "מום", "קבוע", "להקדשן", "ונפדו", "חייבין", "בבכורה", "ובמתנות"] ∧
     (words.drop 26).take 8 = ["ואם", "מתו", "יפדו", "חוץ", "מן", "הבכור", "ומן", "המעשר"]) ∧
    (released .permanentFirst true = true ∧ (mayRedeemDead .permanentFirst exceptional = true ↔ exceptional = false)) := by
  refine ⟨by decide, ?_⟩
  cases exceptional <;> decide

theorem temporary (redeemed : Bool) :
    ((words.drop 39).take 4 = ["או", "מום", "עובר", "להקדשן"] ∧
     (words.drop 69).take 5 = ["ועושין", "תמורה", "ואם", "מתו", "יקברו:"]) ∧
    (released .temporaryFirst redeemed = released .dedicatedFirst redeemed ∧ released .temporaryFirst redeemed = false) := by
  refine ⟨by decide, ?_⟩
  cases redeemed <;> decide

theorem unredeemed (t : Timing) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context14ap7.drop 6).take 4 = ["דמיחלפא", "בקדושת", "הגוף", "למזבח"] ∧
     (words.drop 77).take 8 = ["הא", "לא", "נפדו", "פטורין", "מן", "הבכורה", "ומן", "המתנות"]) ∧
    (released t false = false ∧ (released t true = true ↔ t = .permanentFirst)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem birth (later : Bool) :
    ((context14bp1.drop 0).take 6 = ["נפדין", "תמימים", "או", "אין", "נפדין", "תמימין"] ∧
     (words.drop 108).take 6 = ["דאיעבר", "לפני", "פדיונן", "ואתיליד", "לאחר", "פדיונן"] ∧
     (words.drop 114).take 4 = ["הא", "לפני", "פדיונן", "אסירי"]) ∧
    (freeYoung .permanentFirst later = later ∧ freeYoung .dedicatedFirst later = false) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

end Talmud.TheBlemishBeforeTheDedication
