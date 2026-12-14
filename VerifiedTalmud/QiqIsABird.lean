import VerifiedTalmud.Catalog
/-! 2:1:10. The flags mark a gloss that names a bird and a listing among the unclean birds. The rival gloss κισσός (ivy), given by Rebbi Yose in the name of Rebbi Lia, is a plant; neither of those two is linked. It identifies the qaat of the Torah’s list of birds with the qiq. The second flag marks the qaat being listed in the Torah. -/
namespace Talmud.QiqIsABird
open Catalog

def words : List String := ["וְלֹא", "בְשֶׁמֶן", "קִיק.", "רִבִּי", "יוֹסֵה", "בְשֵׁם", "רִבִּי", "לִיָיא.", "קִיסּוֹסָא.", "רִבִּי", "יוֹנָה", "רִבִּי", "זְעִירָה", "בְשֵׁם", "רַב", "יְהוּדָה.", "עוֹף", "הוּא", "וּשְׁמוֹ", "קִיק.", "תָּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "וְאֶת", "הַקָּאָת", "זֶה", "קִיק."]

abbrev isBird (glossIsBird listedAmongBirds : Bool) := glossIsBird || listedAmongBirds
abbrev supportedByBaraita (qaatIsQiq listedInTorah : Bool) := qaatIsQiq && listedInTorah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 9).take 3 = ["רִבִּי", "יוֹנָה", "רִבִּי"]) else
  if p = «rav-zera» then decide ((words.drop 11).take 3 = ["רִבִּי", "זְעִירָה", "בְשֵׁם"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 3 = ["בְשֵׁם", "רַב", "יְהוּדָה."]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 3 = ["תָּנֵּי", "רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem textualCase (g l : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 16).take 3 = ["עוֹף", "הוּא", "וּשְׁמוֹ"]) ∧
    (isBird g l = false ↔ g = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases l <;> decide

theorem consequence (q : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 23).take 3 = ["וְאֶת", "הַקָּאָת", "זֶה"]) ∧
    (supportedByBaraita q true = true ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.QiqIsABird
