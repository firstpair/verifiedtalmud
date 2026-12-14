import VerifiedTalmud.Catalog
/-! 43a:12–13. Rabba bar Ulla reads the mishna as speaking of a daughter sustained from the estate, who keeps only the surplus of her earnings beyond her keep. The first flag marks a daughter sustained from the estate; the second a surplus. Rabba bar Ulla is identified with rava-bar-ulla, which the catalog also uses for רבה בר עולא. A found object is collected from no one, yet the mishna says “although she has not collected” of earnings and findings together; so it compares earnings to findings. The first flag is the word “collect”; the second that a found object is in the clause. -/
namespace Talmud.SurplusOfTheOrphanDaughter
open Catalog

def paragraph12 : List String := ["אמר", "רבה", "בר", "עולא", "לא", "נצרכה", "אלא", "להעדפה", "אמר", "רבא", "גברא", "רבה", "כרב", "יוסף", "לא", "ידע", "דאיכא", "העדפה", "וקמותיב", "תיובתא"]
def paragraph13 : List String := ["אלא", "אמר", "רבא", "רב", "יוסף", "מתני'", "גופא", "קשיא", "ליה", "דקתני", "מעשה", "ידיה", "ומציאתה", "אע\"פ", "שלא", "גבתה", "מציאתה", "ממאן", "גביא"]

def words : List String := paragraph12 ++ paragraph13
abbrev herOwn (sustained surplus : Bool) := !sustained || surplus
abbrev likeFinding (saysCollect isFinding : Bool) := saysCollect && isFinding

def inPassage (p : Person) : Bool :=
  if p = «rava-bar-ulla» then decide ((words.drop 0).take 4 = ["אמר", "רבה", "בר", "עולא"]) else
  if p = «rava» then decide ((words.drop 8).take 2 = ["אמר", "רבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 2 = ["כרב", "יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava-bar-ulla» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 4 = ["לא", "נצרכה", "אלא", "להעדפה"]) ∧
    (herOwn true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava-bar-ulla» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 36).take 3 = ["מציאתה", "ממאן", "גביא"]) ∧
    (likeFinding true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SurplusOfTheOrphanDaughter
