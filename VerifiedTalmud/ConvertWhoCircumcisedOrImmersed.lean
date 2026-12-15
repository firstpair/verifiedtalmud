import VerifiedTalmud.Catalog
/-! 46a:20. View 0 is Rabbi Eliezer (circumcision suffices, as with our forefathers), 1 Rabbi Yehoshua (immersion suffices, as with the matriarchs), 2 the Sages (both). ר"א is read as Rabbi Eliezer with the English and the parallel dispute with Rabbi Yehoshua. On the Sages’ view he is not a convert until he is both circumcised and immersed. -/
namespace Talmud.ConvertWhoCircumcisedOrImmersed
open Catalog

def words : List String := ["ת\"ר", "גר", "שמל", "ולא", "טבל", "ר\"א", "אומר", "הרי", "זה", "גר", "שכן", "מצינו", "באבותינו", "שמלו", "ולא", "טבלו", "טבל", "ולא", "מל", "ר'", "יהושע", "אומר", "הרי", "זה", "גר", "שכן", "מצינו", "באמהות", "שטבלו", "ולא", "מלו", "וחכמים", "אומרים", "טבל", "ולא", "מל", "מל", "ולא", "טבל", "אין", "גר", "עד", "שימול", "ויטבול"]

abbrev isConvert (circumcised immersed : Bool) (view : Nat) : Bool := if view = 0 then circumcised else if view = 1 then immersed else circumcised && immersed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 1 = ["ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 19).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (c i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 8 = ["ר\"א", "אומר", "הרי", "זה", "גר", "שכן", "מצינו", "באבותינו"]) ∧
    (isConvert true i 0 = true ∧ isConvert c true 1 = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (c i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 39).take 5 = ["אין", "גר", "עד", "שימול", "ויטבול"]) ∧
    (isConvert c i 2 = true ↔ c = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

end Talmud.ConvertWhoCircumcisedOrImmersed
