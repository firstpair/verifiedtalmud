import VerifiedTalmud.Catalog
/-! 104a:6. Test the two independent explanations for the omission of Ahaz and distinguish the named people in the quoted verse. -/
namespace Talmud.AhazTwoExplanations
open Catalog

def words : List String := ["ומפני", "מה", "לא", "מנו", "את", "אחז", "אמר", "ר'", "ירמיה", "בר", "אבא", "מפני", "שמוטל", "בין", "שני", "צדיקים", "בין", "יותם", "לחזקיהו", "רב", "יוסף", "אמר", "מפני", "שהיה", "לו", "בשת", "פנים", "מישעיהו", "שנאמר", "(ישעיהו", "ז,", "ג)", "ויאמר", "ה'", "אל", "ישעיהו", "צא", "נא", "לקראת", "אחז", "אתה", "ושאר", "ישוב", "בנך", "אל", "קצה", "תעלת", "הברכה", "העליונה", "אל", "מסלת", "שדה", "כובס", "מאי", "כובס", "איכא", "דאמרי", "דכבשינהו", "לאפיה", "וחלף", "ואיכא", "דאמרי", "אוכלא", "דקצרי", "סחף", "ארישיה", "וחלף"]

def omitted (byLineage shame : Bool) := byLineage || shame
def addressees := [«isaiah»,«shearjashub»]
def flanking := [«yotam»,«hezekiah»]

def inPassage (p : Person) : Bool :=
  if p = «ahaz» then decide ((words.drop 4).take 2 = ["את", "אחז"]) else
  if p = «yotam» then decide ((words.drop 16).take 2 = ["בין", "יותם"]) else
  if p = «hezekiah» then decide ((words.drop 18).take 1 = ["לחזקיהו"]) else
  if p = «shearjashub» then decide ((words.drop 41).take 3 = ["ושאר", "ישוב", "בנך"]) else
  if p = «isaiah» then decide ((words.drop 34).take 2 = ["אל", "ישעיהו"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 19).take 2 = ["רב", "יוסף"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 8).take 3 = ["ירמיה", "בר", "אבא"]) else
  false

theorem distinct  :
    (inPassage «ahaz» = true ∧
     inPassage «yotam» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «shearjashub» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 16).take 3 = ["בין", "יותם", "לחזקיהו"] ∧
     (words.drop 36).take 8 = ["צא", "נא", "לקראת", "אחז", "אתה", "ושאר", "ישוב", "בנך"]) ∧
    ((flanking ++ addressees).Nodup ∧ «ahaz» ∉ (flanking ++ addressees)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem alternatives (l s : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ahaz» = true ∧
     (words.drop 11).take 5 = ["מפני", "שמוטל", "בין", "שני", "צדיקים"] ∧
     (words.drop 22).take 6 = ["מפני", "שהיה", "לו", "בשת", "פנים", "מישעיהו"]) ∧
    (omitted l s = false ↔ l = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.AhazTwoExplanations
