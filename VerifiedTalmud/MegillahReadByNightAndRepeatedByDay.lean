import VerifiedTalmud.Catalog
/-! 4a:8–9. The flags mark a reading at night and a reading by day. One must read at night and repeat it by day; the speaker is cited by the abbreviation ריב״ל, which names Rabbi Yehoshua ben Levi. Some took “repeat” to mean studying the tractate by day. Rabbi Yirmeya reports from Rabbi Ḥiyya bar Abba that it means reading the Megillah again, as people say “I will finish this section and repeat it”, so the day reading is a second reading. -/
namespace Talmud.MegillahReadByNightAndRepeatedByDay
open Catalog

def paragraph8 : List String := ["ואריב\"ל", "חייב", "אדם", "לקרות", "את", "המגילה", "בלילה", "ולשנותה", "ביום", "שנאמר", "(תהלים", "כב,", "ג)", "אלהי", "אקרא", "יומם", "ולא", "תענה", "ולילה", "ולא", "דומיה", "לי"]
def paragraph9 : List String := ["סבור", "מינה", "למקרייה", "בליליא", "ולמיתנא", "מתניתין", "דידה", "ביממא", "אמר", "להו", "רבי", "ירמיה", "לדידי", "מיפרשא", "לי", "מיניה", "דרבי", "חייא", "בר", "אבא", "כגון", "דאמרי", "אינשי", "אעבור", "פרשתא", "דא", "ואתנייה"]

def words : List String := paragraph8 ++ paragraph9
abbrev readings (night day : Bool) : Nat := (if night then 1 else 0) + (if day then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 1 = ["ואריב\"ל"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 32).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 38).take 4 = ["דרבי", "חייא", "בר", "אבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 1).take 8 = ["חייב", "אדם", "לקרות", "את", "המגילה", "בלילה", "ולשנותה", "ביום"]) ∧
    (readings true true = 2 ∧ readings n false < 2) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 45).take 4 = ["אעבור", "פרשתא", "דא", "ואתנייה"]) ∧
    (readings true d = 2 → d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MegillahReadByNightAndRepeatedByDay
