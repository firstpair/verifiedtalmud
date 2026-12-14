import VerifiedTalmud.Catalog
/-! 28a:6–9. The first flag marks that Rav Ḥana carried such things in his own town and the second that Rav Huna would be honoured by Rav Ḥana’s indignity. Rav Huna would not be honoured at another’s expense, as Rabbi Neḥunya ben HaKana said of himself. He left a peruta of his own money with the shopkeeper; the definition gives the change left over when the payment exceeds the debt. -/
namespace Talmud.NotHonouredByAnothersShame
open Catalog

def paragraph6 : List String := ["שאלו", "תלמידיו", "את", "רבי", "נחוניא", "בן", "הקנה", "במה", "הארכת", "ימים", "אמר", "להם", "מימי", "לא", "נתכבדתי", "בקלון", "חברי", "ולא", "עלתה", "על", "מטתי", "קללת", "חברי", "וותרן", "בממוני", "הייתי"]
def paragraph7 : List String := ["לא", "נתכבדתי", "בקלון", "חברי", "כי", "הא", "דרב", "הונא", "דרי", "מרא", "אכתפיה", "אתא", "רב", "חנא", "בר", "חנילאי", "וקא", "דרי", "מיניה", "א\"ל", "אי", "רגילת", "דדרית", "במאתיך", "דרי", "ואי", "לא", "אתייקורי", "אנא", "בזילותא", "דידך", "לא", "ניחא", "לי"]
def paragraph8 : List String := ["ולא", "עלתה", "על", "מטתי", "קללת", "חברי", "כי", "הא", "דמר", "זוטרא", "כי", "הוה", "סליק", "לפורייה", "אמר", "שרי", "ליה", "לכל", "מאן", "דצערן"]
def paragraph9 : List String := ["וותרן", "בממוני", "הייתי", "דאמר", "מר", "איוב", "וותרן", "בממוניה", "הוה", "שהיה", "מניח", "פרוטה", "לחנוני", "מממוניה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev letCarry (usedToCarryAtHome honouredByHisShame : Bool) := usedToCarryAtHome && !honouredByHisShame
abbrev change (owed paid : Nat) : Nat := paid - owed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehunya-b-hakanah» then decide ((words.drop 3).take 4 = ["רבי", "נחוניא", "בן", "הקנה"]) else
  if p = «rav-huna» then decide ((words.drop 32).take 2 = ["דרב", "הונא"]) else
  if p = «rabbi-chana-b-chanilai» then decide ((words.drop 38).take 4 = ["רב", "חנא", "בר", "חנילאי"]) else
  if p = «mar-zutra» then decide ((words.drop 68).take 2 = ["דמר", "זוטרא"]) else
  if p = «job-of-uz» then decide ((words.drop 85).take 1 = ["איוב"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-nehunya-b-hakanah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-chana-b-chanilai» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 46).take 5 = ["אי", "רגילת", "דדרית", "במאתיך", "דרי"]) ∧
    (letCarry u true = false ∧ letCarry true false = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a : Nat) :
    (inPassage «rabbi-nehunya-b-hakanah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-chana-b-chanilai» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 89).take 5 = ["שהיה", "מניח", "פרוטה", "לחנוני", "מממוניה"]) ∧
    (change 0 1 = 1 ∧ change a a = 0) := by
  refine ⟨by decide, ?_⟩
  unfold change
  omega

end Talmud.NotHonouredByAnothersShame
