import VerifiedTalmud.Catalog
/-! 5b:5–6. Code 0 is a place name, code 1 folly; Rabbi Eliezer reads Shittim as its name, Rabbi Yehoshua as engaging in folly. The two are the tanna’im Rabbi Eliezer ben Hyrcanus and Rabbi Yehoshua ben Ḥananya, as the Gemara calls it a dispute of tanna’im. Code 2 is that the women met them naked, code 3 that all became impure with seminal emissions. -/
namespace Talmud.ShittimAndTheCallToSacrifices
open Catalog

def paragraph5 : List String := ["ועוד", "שאלתיו", "מאי", "לשון", "שטים", "ואמר", "לי", "שטים", "שמה", "כתנאי", "ר'", "אליעזר", "אומר", "שטים", "שמה", "רבי", "יהושע", "אומר", "שנתעסקו", "בדברי", "שטות"]
def paragraph6 : List String := ["(במדבר", "כה,", "ב)", "ותקראן", "לעם", "לזבחי", "אלהיהן", "רבי", "אליעזר", "אומר", "ערומות", "פגעו", "בהן", "ר'", "יהושע", "אומר", "שנעשו", "כולן", "בעלי", "קריין:"]

def words : List String := paragraph5 ++ paragraph6
def reading (p : Person) (verse : Nat) : Nat := if p = «rabbi-eliezer-b-hyrcanus» then (if verse = 1 then 0 else 2) else (if verse = 1 then 1 else 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 4 = ["ר'", "אליעזר", "אומר", "שטים"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 15).take 4 = ["רבי", "יהושע", "אומר", "שנתעסקו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 7).take 2 = ["שטים", "שמה"]) ∧
    (reading «rabbi-eliezer-b-hyrcanus» 1 = 0 ∧ reading «rabbi-yehoshua-b-hananyah» 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 31).take 3 = ["ערומות", "פגעו", "בהן"]) ∧
    (reading «rabbi-eliezer-b-hyrcanus» 2 = 2 ∧ reading «rabbi-yehoshua-b-hananyah» 2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShittimAndTheCallToSacrifices
