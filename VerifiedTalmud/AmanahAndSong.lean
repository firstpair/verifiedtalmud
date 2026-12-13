import VerifiedTalmud.Catalog
/-! 4:4:7. Rabbi Justus of Shunem associates the exiles’ song with reaching the named boundary. On a forward path the arrival condition persists. A single forward step first reaches the boundary exactly from the preceding position. This models arrival alone. -/
namespace Talmud.AmanahAndSong
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוּסְטָא", "בַּר", "שׁוּנֵם", "לִכְשֶׁיַּגִּיעוּ", "הַגָּלִיּוֹת", "לְטַוְורוֹס", "אֲמָנֹס", "הֵן", "עֲתִידוֹת", "לוֹמַר", "שִׁירָה.", "מַה", "טַעַם", "תָּשׁוּרִי", "מֵרֹאשׁ", "אֲמָנָה."]

def reached (position boundary : Nat) := boundary ≤ position

def inPassage (p : Person) : Bool :=
  if p = «rebbi-justus-b-shunem» then decide ((words.drop 2).take 3 = ["יוּסְטָא", "בַּר", "שׁוּנֵם"]) else
  false

theorem textualCase (x b y : Nat) :
    (inPassage «rebbi-justus-b-shunem» = true ∧
     (words.drop 5).take 8 = ["לִכְשֶׁיַּגִּיעוּ", "הַגָּלִיּוֹת", "לְטַוְורוֹס", "אֲמָנֹס", "הֵן", "עֲתִידוֹת", "לוֹמַר", "שִׁירָה."]) ∧
    (reached x b → x ≤ y → reached y b) := by
  refine ⟨by decide, ?_⟩
  unfold reached
  omega

theorem consequence (x b : Nat) :
    (inPassage «rebbi-justus-b-shunem» = true ∧
     (words.drop 15).take 3 = ["תָּשׁוּרִי", "מֵרֹאשׁ", "אֲמָנָה."]) ∧
    ((¬reached x b ∧ reached (x+1) b) ↔ b = x+1) := by
  refine ⟨by decide, ?_⟩
  unfold reached
  omega

end Talmud.AmanahAndSong
