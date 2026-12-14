import VerifiedTalmud.Catalog
/-! 33a:18–19. The first flag marks half damages, the second damage done by pebbles. Half damages for pebbles are money by tradition, so the oath of testimony applies to them. The first flag marks Yom Kippur, the second the view of Rabbi Neḥunya ben HaKana. He treats Yom Kippur like Shabbat, exempting from payment one who is liable to excision; the mishna rejects this. -/
namespace Talmud.NehunyaYomKippurLikeShabbat
open Catalog

def paragraph18 : List String := ["מאי", "קמ\"ל", "כולה", "ממונא", "הוא", "רישא", "חדא", "קמ\"ל", "סיפא", "חדא", "קמ\"ל", "רישא", "חדא", "קמ\"ל", "דחצי", "נזק", "צרורות", "ממונא", "הוא"]
def paragraph19 : List String := ["סיפא", "חדא", "קמ\"ל", "ושהדליק", "את", "גדישי", "ביוה\"כ", "לאפוקי", "מאי", "לאפוקי", "מדר'", "נחוניא", "בן", "הקנה", "דתניא", "ר'", "נחוניא", "בן", "הקנה", "היה", "עושה", "יוה\"כ", "כשבת", "לתשלומין", "מה", "שבת", "כו'"]

def words : List String := paragraph18 ++ paragraph19
abbrev isMoney (halfDamage pebbles : Bool) := !halfDamage || pebbles
abbrev paysDamages (yomKippur nehunyaView : Bool) := !(yomKippur && nehunyaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehunya-b-hakanah» then decide ((words.drop 34).take 5 = ["ר'", "נחוניא", "בן", "הקנה", "היה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-nehunya-b-hakanah» = true ∧
     (words.drop 14).take 5 = ["דחצי", "נזק", "צרורות", "ממונא", "הוא"]) ∧
    (isMoney true true = true ∧ isMoney false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-nehunya-b-hakanah» = true ∧
     (words.drop 41).take 2 = ["כשבת", "לתשלומין"]) ∧
    (paysDamages true true = false ∧ paysDamages false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NehunyaYomKippurLikeShabbat
