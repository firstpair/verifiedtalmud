import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52b:1, 52b:2, 52b:3. Assume a cover that supports oxen alone and camels which could weaken it before oxen fall. Only occasional visits distinguish the two foresight standards. Rabbi Yitzḥak bar bar Ḥana supplies hidden internal decay. If the initial cover can bear both, failure through that hidden defect leaves the choice of foresight standard irrelevant. The next attempted inference also has an alternative. Frequent camels already yield liability and absent camels exemption under either rule for occasional visits. -/
namespace Talmud.AnUnseenDefectAndOccasionalCamels
open Catalog

def paragraph1 : List String := ["ולא", "כראוי", "לגמלים", "ואי", "דשכיחי", "גמלים", "אמאי", "פטור", "פושע", "הוא", "ואי", "דלא", "שכיחי", "גמלים", "פשיטא", "אנוס", "הוא", "אלא", "לאו", "דאתיין", "לפרקים", "ואתו", "גמלים", "וארעוה", "ואתו", "שוורים", "ונפלו", "ביה", "וקתני", "פטור", "אלמא", "כיון", "דהשתא", "ליכא", "אנוס", "הוא"]
def paragraph2 : List String := ["אמרי", "לא", "לעולם", "כראוי", "לשוורים", "וכראוי", "לגמלים", "ודקא", "קשיא", "לך", "היכי", "נפול", "א\"ר", "יצחק", "בר", "בר", "חנה", "שהתליע", "מתוכו"]
def paragraph3 : List String := ["ת\"ש", "לא", "כסהו", "כראוי", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "חייב", "היכי", "דמי", "אילימא", "לא", "כראוי", "לשוורים", "ולא", "כראוי", "לגמלים", "פשיטא", "צריכא", "למימר", "דחייב", "אלא", "לאו", "כראוי", "לשוורים", "ולא", "כראוי", "לגמלים", "היכי", "דמי", "אי", "דשכיחי", "גמלים", "פושע", "הוא", "ואי", "דלא", "שכיחי", "גמלים", "אנוס", "הוא"]
def context52ap14 : List String := ["ת\"ש", "כסהו", "כראוי", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור", "ה\"ד", "אילימא", "כראוי", "לשוורים", "וכראוי", "לגמלים", "היכי", "נפול", "אלא", "לאו", "כראוי", "לשוורים"]
def context52bp4 : List String := ["אלא", "לאו", "דאתיין", "לפרקים", "ואתו", "גמלים", "וארעוהו", "ואתו", "שוורים", "ונפלו", "ביה", "וקתני", "חייב", "אלמא", "כיון", "דאתיין", "לפרקים", "פושע", "הוא", "דאיבעי", "ליה", "אסוקי", "אדעתיה"]
def context52bp5 : List String := ["לעולם", "כראוי", "לשוורים", "ולא", "כראוי", "לגמלים", "ושכיחי", "גמלים", "ודקא", "קשיא", "לך", "פושע", "הוא", "איידי", "דנסיב", "רישא", "כסהו", "כראוי", "נסיב", "סיפא", "נמי", "לא", "כסהו", "כראוי"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

inductive Traffic where
  | never | occasional | common
  deriving DecidableEq
def negligent (traffic : Traffic) (foreseeOccasional camelProof : Bool) :=
  !camelProof && (decide (traffic = .common) || (decide (traffic = .occasional) && foreseeOccasional))

def inPassage (p : Person) : Bool :=
  if p = «yitzhak-bar-bar-hana» then decide ((words.drop 48).take 5 = ["א\"ר", "יצחק", "בר", "בר", "חנה"]) else
  false

theorem intermediate (t : Traffic) :
    ((context52ap14.drop 18).take 4 = ["אלא", "לאו", "כראוי", "לשוורים"] ∧
     (words.drop 3).take 5 = ["ואי", "דשכיחי", "גמלים", "אמאי", "פטור"] ∧
     (words.drop 17).take 4 = ["אלא", "לאו", "דאתיין", "לפרקים"]) ∧
    (negligent t true false ≠ negligent t false false ↔ t = .occasional) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem decay (t : Traffic) (strict : Bool) :
    (inPassage «yitzhak-bar-bar-hana» = true ∧
     (words.drop 39).take 4 = ["כראוי", "לשוורים", "וכראוי", "לגמלים"] ∧
     (words.drop 53).take 2 = ["שהתליע", "מתוכו"]) ∧
    (negligent t strict true = false) := by
  refine ⟨by decide, ?_⟩
  simp [negligent]

theorem otherClause (strict : Bool) :
    ((context52bp4.drop 13).take 6 = ["אלמא", "כיון", "דאתיין", "לפרקים", "פושע", "הוא"] ∧
     (context52bp5.drop 6).take 2 = ["ושכיחי", "גמלים"] ∧
     (words.drop 56).take 3 = ["לא", "כסהו", "כראוי"] ∧
     (words.drop 88).take 11 = ["אי", "דשכיחי", "גמלים", "פושע", "הוא", "ואי", "דלא", "שכיחי", "גמלים", "אנוס", "הוא"]) ∧
    (negligent .common strict false = true ∧ negligent .never strict false = false ∧ negligent .occasional strict false = strict) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> decide

end Talmud.AnUnseenDefectAndOccasionalCamels
