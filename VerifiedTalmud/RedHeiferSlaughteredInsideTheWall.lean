import VerifiedTalmud.Catalog
/-! 113a:3–4. The flags select Rabbi Yoḥanan’s view, say the place was examined, and say the slaughter was inside the wall. All of Eretz Yisrael counts as examined, so Reish Lakish’s reading would never invalidate a site. For Rabbi Yoḥanan the heifer slaughtered inside the walls of Jerusalem is the case meant, whether or not the place was examined. -/
namespace Talmud.RedHeiferSlaughteredInsideTheWall
open Catalog

def paragraph3 : List String := ["גמ׳", "מאי", "חוץ", "מגתה", "אמר", "ר\"ל", "חוץ", "ממקום", "הבדוק", "לה", "אמר", "לו", "רבי", "יוחנן", "והלא", "כל", "א\"י", "בדוקה", "היא"]
def paragraph4 : List String := ["אלא", "א\"ר", "יוחנן", "כגון", "ששחטה", "לפנים", "מן", "חומת", "ירושלים"]

def words : List String := paragraph3 ++ paragraph4
abbrev invalidSite (yohananView examinedPlace insideWall : Bool) := if yohananView then insideWall else !examinedPlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 3 = ["אמר", "ר\"ל", "חוץ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 5 = ["אמר", "לו", "רבי", "יוחנן", "והלא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 5 = ["והלא", "כל", "א\"י", "בדוקה", "היא"]) ∧
    (invalidSite false true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (e w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 6 = ["כגון", "ששחטה", "לפנים", "מן", "חומת", "ירושלים"]) ∧
    (invalidSite true e w = w) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.RedHeiferSlaughteredInsideTheWall
