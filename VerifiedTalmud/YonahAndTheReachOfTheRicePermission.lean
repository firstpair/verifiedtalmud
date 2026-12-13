import VerifiedTalmud.Catalog
/-! 2:1:16. Test the proposed extension along a line, without taking it as a ruling. Two nonnegative positions symmetric about the center satisfy the same distance bound. Two permitted points under the proposed symmetric reading cannot be more than twice the stated distance apart. At equality both must be endpoints. -/
namespace Talmud.YonahAndTheReachOfTheRicePermission
open Catalog

def words : List String := ["תַּנִּי", "הָאוֹרֶז", "שֶׁבְּחוֹלַת", "אַנְטוֹכִיָּא", "מוּתָּר", "בִּמְקוֹמוֹ.", "רִבִּי", "לָעְזָר", "בֵּי", "רִבִּי", "יוֹסֵי", "הִתִּיר", "עַד", "כדון.", "רִבִּי", "יוֹנָה", "בְּעֵי", "וּכְמִידָּתָהּ", "לְכָל", "רוּחַ."]

abbrev reaches (center distance place : Nat) := place ≤ center + distance ∧ center ≤ place + distance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 7).take 4 = ["לָעְזָר", "בֵּי", "רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yonah» then decide ((words.drop 14).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 1).take 5 = ["הָאוֹרֶז", "שֶׁבְּחוֹלַת", "אַנְטוֹכִיָּא", "מוּתָּר", "בִּמְקוֹמוֹ."] ∧
     (words.drop 11).take 3 = ["הִתִּיר", "עַד", "כדון."] ∧
     (words.drop 17).take 3 = ["וּכְמִידָּתָהּ", "לְכָל", "רוּחַ."]) ∧
    (a + b = c + c → (reaches c d a ↔ reaches c d b)) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 14).take 3 = ["רִבִּי", "יוֹנָה", "בְּעֵי"] ∧
     (words.drop 17).take 3 = ["וּכְמִידָּתָהּ", "לְכָל", "רוּחַ."]) ∧
    (reaches c d a → reaches c d b → a + 2*d ≤ b → a+d = c ∧ b = c+d) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

end Talmud.YonahAndTheReachOfTheRicePermission
