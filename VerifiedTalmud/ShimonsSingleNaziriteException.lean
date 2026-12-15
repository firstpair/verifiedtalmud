import VerifiedTalmud.Catalog
/-! 9b:5. Count instances of eating this specific type of guilt offering. The southern visitor accounts for one. Even with no other visitors counted, a second instance would exceed the reported total. -/
namespace Talmud.ShimonsSingleNaziriteException
open Catalog

def words : List String := ["דתניא", "אמר", "(רבי)", "שמעון", "הצדיק", "מימי", "לא", "אכלתי", "אשם", "נזיר", "טמא", "אלא", "אחד", "פעם", "אחת", "בא", "אדם", "אחד", "נזיר", "מן", "הדרום", "וראיתיו", "שהוא", "יפה", "עינים", "וטוב", "רואי", "וקווצותיו", "סדורות", "לו", "תלתלים", "אמרתי", "לו", "בני", "מה", "ראית", "להשחית", "את", "שערך", "זה", "הנאה"]

abbrev fits (south others : Nat) := south = 1 ∧ south + others = 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatzaddik» then decide ((words.drop 3).take 2 = ["שמעון", "הצדיק"]) else
  false

theorem textualCase (n m : Nat) :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 5).take 8 = ["מימי", "לא", "אכלתי", "אשם", "נזיר", "טמא", "אלא", "אחד"]) ∧
    (fits n m → m = 0) := by
  refine ⟨by decide, ?_⟩
  unfold fits; omega

theorem consequence (n : Nat) :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 13).take 8 = ["פעם", "אחת", "בא", "אדם", "אחד", "נזיר", "מן", "הדרום"]) ∧
    (¬ fits (n+2) 0) := by
  refine ⟨by decide, ?_⟩
  unfold fits; omega

end Talmud.ShimonsSingleNaziriteException
