import VerifiedTalmud.Catalog
/-! 10:5:3. Both answers are the same word, coded as zero. The flags mark liquid that only moistens and liquid that drips. Moistening is enough. -/
namespace Talmud.MoistureThatJoins
open Catalog

def words : List String := ["רַב", "אָמַר.", "בְּפִיחָה.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "בְּפִיחָה.", "דִּלֹ", "כֵן", "רִבִּי", "יוּדָה", "כְדַעְתֵּיהּ", "דְּאָמַר.", "מַשְׁקֶה", "טוֹפַח", "חִיבּוּר."]

abbrev answer (p : Person) : Option Nat := if p = «rav» then some 0 else if p = «rabbi-yochanan-b-napacha» then some 0 else none
abbrev joined (moistening dripping : Bool) := moistening

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["רִבִּי", "יוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 4 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "בְּפִיחָה."]) ∧
    (answer «rav» = answer «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 3 = ["מַשְׁקֶה", "טוֹפַח", "חִיבּוּר."]) ∧
    (joined m d = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

end Talmud.MoistureThatJoins
