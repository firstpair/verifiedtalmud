import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20b:2–3. Code the size of a bean as one and a spot visible on the head as two. Rabbi Yoḥanan reports his measure in the name of a tanna cited by abbreviation. Count each stated measure once. -/
namespace Talmud.BaldSpotMeasures
open Catalog

def paragraph2 : List String := ["וכמה", "שיעור", "קרחה", "רב", "הונא", "אומר", "כדי", "שיראה", "מראשו", "רבי", "יוחנן", "אומר", "משום", "ר\"א", "ברבי", "שמעון", "כגריס", "(כתנאי", "כמה", "שיעור", "קרחה", "כגריס)", "אחרים", "אומרים", "כדי", "שיראה", "מראשו"]
def paragraph3 : List String := ["אמר", "רב", "יהודה", "בר", "חביבא", "פליגי", "בה", "תלתא", "תנאי", "חד", "אומר", "כגריס", "וחד", "אומר", "כדי", "שיראה", "מראשו", "וחד", "אומר", "כשתי", "שערות", "ואיכא", "דמפיק", "שתי", "שערות", "ומעייל", "בכעדשה", "וסימנך", "בהרת", "כגריס", "ומחיה", "בכעדשה"]

def words : List String := paragraph2 ++ paragraph3
abbrev measure (p : Person) : Nat := if p = «rabbi-yochanan-b-napacha» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 3 = ["רבי", "יוחנן", "אומר"]) else
  if p = «rav-yehudah-b-haviva» then decide ((words.drop 28).take 4 = ["רב", "יהודה", "בר", "חביבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((paragraph2.drop 13).take 3 = ["ר\"א", "ברבי", "שמעון"]) else
  if p = «shimon-bar-yochai» then decide ((paragraph2.drop 14).take 2 = ["ברבי", "שמעון"]) else
  false

theorem textualCase  :
    (participant «rabbi-elazar-b-shimon» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-haviva» = true ∧
     (words.drop 3).take 9 = ["רב", "הונא", "אומר", "כדי", "שיראה", "מראשו", "רבי", "יוחנן", "אומר"]) ∧
    (measure «rav-huna» = 2 ∧ measure «rabbi-yochanan-b-napacha» = 1 ∧ measure «rav-huna» ≠ measure «rabbi-yochanan-b-napacha»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (participant «rabbi-elazar-b-shimon» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-haviva» = true ∧
     (words.drop 32).take 16 = ["פליגי", "בה", "תלתא", "תנאי", "חד", "אומר", "כגריס", "וחד", "אומר", "כדי", "שיראה", "מראשו", "וחד", "אומר", "כשתי", "שערות"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BaldSpotMeasures
