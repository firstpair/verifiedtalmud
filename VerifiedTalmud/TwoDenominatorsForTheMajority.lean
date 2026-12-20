import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 57b:18. Under the challenge to Shmuel, compare the proposed readings of “majority.” Even with the same denominator and with sensed events a subset, the two strict majorities can disagree. Numbers are illustrative. Model the possibility of an unnoticed sensation without deciding that it occurred. In a record with one unresolved entry, compare both completions. Separate this reply from Rav Yirmeya of Difti’s subsequent answer about stains. -/
namespace Talmud.TwoDenominatorsForTheMajority
open Catalog

def words : List String := ["לא", "אם", "רוב", "ימיה", "בהרגשה", "חזיא", "טמאה", "דאימור", "ארגשה", "ולאו", "אדעתה"]
def context57bp23 : List String := ["קתני", "מיהת", "על", "בשרה", "ספק", "טמא", "ספק", "טהור", "טמא", "ואע\"ג", "דלא", "הרגישה", "ועוד", "תנן", "הרואה", "כתם", "על", "בשרה", "כנגד", "בית", "התורפה", "טמאה", "ואע\"ג", "דלא", "הרגישה", "אמר", "רב", "ירמיה", "מדפתי", "מודה", "שמואל", "שהיא", "טמאה"]
def context57bp17 : List String := ["מאי", "הלך", "אחר", "הרוב", "לאו", "אם", "רוב", "ימיה", "טמאין", "טמאה", "ואע\"ג", "דלא", "ארגשה"]
def context57bp16 : List String := ["תא", "שמע", "נמצאת", "אתה", "אומר", "ג'", "ספקות", "באשה", "על", "בשרה", "ספק", "טמא", "ספק", "טהור", "טמא", "על", "חלוקה", "ספק", "טמא", "ספק", "טהור", "טהור", "ובמגעות", "ובהיסטות", "הלך", "אחר", "הרוב"]


def majority (yes allDays : Nat) : Prop := 2*yes > allDays

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context57bp23.drop 30).take 3 = ["שמואל", "שהיא", "טמאה"]) else
  if p = «rav-yirmeyah-of-difti» then decide ((context57bp23.drop 26).take 3 = ["רב", "ירמיה", "מדפתי"]) else
  false

theorem differentEvents :
    (inPassage «shmuel-(amora)» = true ∧
     (context57bp17.drop 5).take 4 = ["אם", "רוב", "ימיה", "טמאין"] ∧
     (context57bp16.drop 22).take 5 = ["ובמגעות", "ובהיסטות", "הלך", "אחר", "הרוב"] ∧
     (words.drop 0).take 6 = ["לא", "אם", "רוב", "ימיה", "בהרגשה", "חזיא"]) ∧
    (majority 4 7 ∧ ¬majority 3 7) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

theorem overlooked (n total : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     (context57bp17.drop 5).take 4 = ["אם", "רוב", "ימיה", "טמאין"] ∧
     (words.drop 7).take 4 = ["דאימור", "ארגשה", "ולאו", "אדעתה"]) ∧
    (n < total → ((¬ majority n total ∧ majority (n+1) total) ↔ total = 2*n ∨ total = 2*n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

end Talmud.TwoDenominatorsForTheMajority
