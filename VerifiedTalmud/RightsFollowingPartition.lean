import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7a:14. The speakers named across the page are Mar Yanuka and Mar Keshisha, sons of Rav Ḥisda, addressing Rav Ashi. In Rav Naḥman’s report from Shmuel, the right to light fails along with each listed use. In the continuation Rava preserves the rights. Treat the partition as silent about special terms and compare all four uses. -/
namespace Talmud.RightsFollowingPartition
open Catalog

def words : List String := ["אמרו", "ליה"]

def context7bp1 : List String := ["מר", "ינוקא", "ומר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי", "נהרדעי", "לטעמייהו", "דאמר", "ר\"נ", "אמר", "שמואל", "האחין", "שחלקו", "אין", "להן", "לא", "דרך", "זה", "על", "זה"]
def context7bp2 : List String := ["ולא", "חלונות", "זה", "על", "זה", "ולא", "סולמות", "זה", "על", "זה", "ולא", "אמת", "המים", "זה", "על", "זה", "והזהרו", "בהן", "שהלכות", "קבועות", "הן", "ורבא", "אמר", "יש", "להן:"]
inductive Use where
  | way | windows | ladders | channel
  deriving DecidableEq
def reserved (rava : Bool) : Use → Bool
  | .way | .windows | .ladders | .channel => rava
def inPassage (p : Person) : Bool :=
  if p = «mar-yanuka» then decide ((context7bp1.drop 0).take 2 = ["מר", "ינוקא"]) else
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((context7bp1.drop 2).take 2 = ["ומר", "קשישא"]) else
  if p = «rav-chisda» then decide ((context7bp1.drop 4).take 3 = ["בריה", "דרב", "חסדא"]) else
  if p = «rav-ashi» then decide ((context7bp1.drop 7).take 2 = ["לרב", "אשי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context7bp1.drop 11).take 2 = ["דאמר", "ר\"נ"]) else
  if p = «shmuel-(amora)» then decide ((context7bp1.drop 13).take 2 = ["אמר", "שמואל"]) else
  if p = «rava» then decide ((context7bp2.drop 21).take 4 = ["ורבא", "אמר", "יש", "להן:"]) else
  false

theorem textualCase (u : Use) :
    (inPassage «mar-yanuka» = true ∧
     inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["אמרו", "ליה"]) ∧
    (((context7bp1.drop 15).take 9 = ["האחין", "שחלקו", "אין", "להן", "לא", "דרך", "זה", "על", "זה"] ∧ (context7bp2.drop 0).take 16 = ["ולא", "חלונות", "זה", "על", "זה", "ולא", "סולמות", "זה", "על", "זה", "ולא", "אמת", "המים", "זה", "על", "זה"]) ∧ (reserved false .windows = false ∧ reserved false u = reserved false .windows)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Use) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמרו", "ליה"]) ∧
    (((context7bp1.drop 15).take 9 = ["האחין", "שחלקו", "אין", "להן", "לא", "דרך", "זה", "על", "זה"] ∧ (context7bp2.drop 0).take 16 = ["ולא", "חלונות", "זה", "על", "זה", "ולא", "סולמות", "זה", "על", "זה", "ולא", "אמת", "המים", "זה", "על", "זה"]) ∧ (reserved false u ≠ reserved true u)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.RightsFollowingPartition
