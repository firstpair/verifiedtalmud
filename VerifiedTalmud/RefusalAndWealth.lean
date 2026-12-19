import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TheLastTwoSourcesOfAkivasWealth
/-! 50a:1, 50a:8. In Rabbi Yehuda’s answer to the messenger of Rabban Shimon ben Gamliel, the mat supplies a contrast between availability and willingness. Model only the choice expressed in the narrative. Following the aligned English, provisionally count the convoy and matron separately after three earlier items. Count the wife of Turnus Rufus and Ketia bar Shalom once each. Exactly one consolidation among the first five is then needed. The arithmetic does not decide how to group them. -/
namespace Talmud.RefusalAndWealth
open Catalog

def paragraph1 : List String := ["דלי", "ציפתא", "ואמר", "ליה", "לשלוחא", "חזי", "מאי", "איכא", "מיהו", "לא", "ניחא", "לי", "דאיתהני", "בהדין", "עלמא"]
def paragraph8 : List String := ["דמן", "דסרוקיתא", "ומן", "מטרוניתא"]

def words : List String := paragraph1 ++ paragraph8
def context49bp13 : List String := ["זימנא", "חדא", "גזר", "רבן", "שמעון", "בן", "גמליאל", "תעניתא", "ר'", "יהודה", "לא", "אתא", "לבי", "תעניתא", "אמרין", "ליה", "לא", "אית", "ליה", "כסויא", "שדר", "ליה", "גלימא", "ולא", "קביל"]
def context50ap6 : List String := ["מן", "שית", "מילי", "איעתר", "רבי", "עקיבא", "מן", "כלבא", "שבוע", "מן", "אילא", "דספינתא", "דכל", "ספינתא", "עבדין", "ליה", "מין", "עינא", "זימנא", "חדא", "אנשיוה", "על", "כיף", "ימא", "אתא", "הוא", "אשכחיה"]
def context50ap8 : List String := ["דמן", "דסרוקיתא", "ומן", "מטרוניתא"]
def context50bp1 : List String := ["ומן", "אשתו", "של", "טורנוסרופוס", "ומן", "קטיעא", "בר", "שלום:"]
def context50ap7 : List String := ["ומן", "גווזא", "דזימנא", "חדא", "יהיב", "ארבעה", "זוזי", "לספונאי", "אמר", "להו", "אייתי", "לי", "מדעם", "ולא", "אשכחו", "אלא", "גווזא", "על", "כיף", "ימא", "אתיוה", "ליה", "אמרו", "ליה", "עביד", "מרנא", "עליה", "אישתכח", "דהוה", "מלי", "דינרי", "דזימנא", "חדא", "טבעת", "ספינתא", "וכולי", "עיסקא", "הוה", "מחית", "בההוא", "גווזא", "ואישתכח", "בההוא", "זימנא"]
def accepts (available wants : Bool) := available && wants
abbrev agrees (combined : Nat) := TheLastTwoSourcesOfAkivasWealth.six2072 (3 + 2 - combined) 1 1
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context49bp13.drop 8).take 4 = ["ר'", "יהודה", "לא", "אתא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context49bp13.drop 3).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-akiva» then decide ((context50ap6.drop 3).take 3 = ["איעתר", "רבי", "עקיבא"]) else
  if p = «matron-akiva-wealth» then decide ((context50ap8.drop 3).take 1 = ["מטרוניתא"]) else
  if p = «wife-of-turnus-rufus» then decide ((context50bp1.drop 1).take 3 = ["אשתו", "של", "טורנוסרופוס"]) else
  if p = «ketiya-b-shalom» then decide ((context50bp1.drop 5).take 3 = ["קטיעא", "בר", "שלום:"]) else
  false

theorem mat  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 2 = ["דלי", "ציפתא"] ∧
     (words.drop 9).take 6 = ["לא", "ניחא", "לי", "דאיתהני", "בהדין", "עלמא"]) ∧
    (accepts true false = false ∧ accepts true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem six (n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «matron-akiva-wealth» = true ∧
     inPassage «wife-of-turnus-rufus» = true ∧
     inPassage «ketiya-b-shalom» = true ∧
     (words.drop 15).take 4 = ["דמן", "דסרוקיתא", "ומן", "מטרוניתא"]) ∧
    (((context50ap6.drop 0).take 3 = ["מן", "שית", "מילי"] ∧ (context50ap7.drop 0).take 2 = ["ומן", "גווזא"]) ∧ (agrees n ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold agrees TheLastTwoSourcesOfAkivasWealth.six2072
  omega

end Talmud.RefusalAndWealth
