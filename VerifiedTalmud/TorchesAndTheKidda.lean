import VerifiedTalmud.Catalog
/-! 53a:7–8. The first flag marks that he performed the feat and the second that anyone else could. Since the scene is the Water-Drawing Celebration of the Temple, he is taken to be the first of that name. The flags mark the kidda he demonstrated before Rabbi and his words against Heaven, which Rabbi Elazar mentions; the Gemara says both caused it. -/
namespace Talmud.TorchesAndTheKidda
open Catalog

def paragraph7 : List String := ["תניא", "אמרו", "עליו", "על", "רבן", "שמעון", "בן", "גמליאל", "כשהיה", "שמח", "שמחת", "בית", "השואבה", "היה", "נוטל", "שמנה", "אבוקות", "של", "אור", "וזורק", "אחת", "ונוטל", "אחת", "ואין", "נוגעות", "זו", "בזו", "וכשהוא", "משתחוה", "נועץ", "שני", "גודליו", "בארץ", "ושוחה", "ונושק", "את", "הרצפה", "וזוקף", "ואין", "כל", "בריה", "יכולה", "לעשות", "כן", "וזו", "היא", "קידה"]
def paragraph8 : List String := ["לוי", "אחוי", "קידה", "קמיה", "דרבי", "ואיטלע", "והא", "גרמא", "ליה", "והאמר", "רבי", "אלעזר", "לעולם", "אל", "יטיח", "אדם", "דברים", "כלפי", "מעלה", "שהרי", "אדם", "גדול", "הטיח", "דברים", "כלפי", "מעלה", "ואיטלע", "ומנו", "לוי", "הא", "והא", "גרמא", "ליה"]

def words : List String := paragraph7 ++ paragraph8
abbrev unique (heDoes othersCan : Bool) := heDoes && !othersCan
abbrev lamed (kidda spokeAgainstHeaven : Bool) := kidda && spokeAgainstHeaven

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel» then decide ((words.drop 4).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «levi-b-sisi» then decide ((words.drop 47).take 3 = ["לוי", "אחוי", "קידה"]) else
  if p = «rabi» then decide ((words.drop 50).take 3 = ["קמיה", "דרבי", "ואיטלע"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 56).take 4 = ["והאמר", "רבי", "אלעזר", "לעולם"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabban-shimon-b-gamliel» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 38).take 6 = ["ואין", "כל", "בריה", "יכולה", "לעשות", "כן"]) ∧
    (unique true o = !o ∧ unique false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (k s : Bool) :
    (inPassage «rabban-shimon-b-gamliel» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 76).take 4 = ["הא", "והא", "גרמא", "ליה"]) ∧
    (lamed k s = true ↔ (k = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.TorchesAndTheKidda
