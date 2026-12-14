import VerifiedTalmud.Catalog
/-! 32a:11–13. The flag marks Rabbi’s view; the number is the count of blessings, nine. Rabbi joins it to Kingship in the fourth blessing, as on every festival. In the middle, with Remembrances, the fifth of nine. At Usha he rejected Rabbi Yoḥanan ben Beroka’s practice (that of Rabbi Yoḥanan ben Nuri) and approved that of Rabbi Ḥanina son of Rabbi Yosei HaGelili. The Rabban Shimon of Usha is taken as the second of that name; the catalog spells the son of Rabbi Yosei HaGelili חנניא. -/
namespace Talmud.SanctificationWithKingshipOrRemembrance
open Catalog

def paragraph11 : List String := ["והיכן", "אומרה", "לקדושת", "היום", "תניא", "רבי", "אומר", "עם", "המלכיות", "אומרה", "מה", "מצינו", "בכל", "מקום", "ברביעית", "אף", "כאן", "ברביעית"]
def paragraph12 : List String := ["רשב\"ג", "אומר", "עם", "הזכרונות", "אומרה", "מה", "מצינו", "בכל", "מקום", "באמצע", "אף", "כאן", "באמצע"]
def paragraph13 : List String := ["וכשקידשו", "ב\"ד", "את", "השנה", "באושא", "ירד", "ר'", "יוחנן", "בן", "ברוקא", "לפני", "רשב\"ג", "ועשה", "כר'", "יוחנן", "בן", "נורי", "אמר", "לו", "רבן", "שמעון", "לא", "היו", "נוהגין", "כן", "ביבנה", "ליום", "השני", "ירד", "רבי", "חנינא", "בנו", "של", "רבי", "יוסי", "הגלילי", "ועשה", "כר\"ע", "אמר", "רשב\"ג", "כך", "היו", "נוהגין", "ביבנה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev slot (withKingship : Bool) (total : Nat) : Nat := if withKingship then 4 else total / 2 + 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 1 = ["רבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 50).take 2 = ["רבן", "שמעון"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 38).take 3 = ["יוחנן", "בן", "ברוקא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 45).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «rabbi-hananya-b-rabbi-yosei-hagelili» then decide ((words.drop 61).take 6 = ["חנינא", "בנו", "של", "רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-hananya-b-rabbi-yosei-hagelili» = true ∧
     (words.drop 7).take 3 = ["עם", "המלכיות", "אומרה"]) ∧
    (slot true 9 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-hananya-b-rabbi-yosei-hagelili» = true ∧
     (words.drop 20).take 3 = ["עם", "הזכרונות", "אומרה"]) ∧
    (slot false 9 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SanctificationWithKingshipOrRemembrance
