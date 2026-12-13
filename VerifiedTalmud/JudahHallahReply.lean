import VerifiedTalmud.Catalog
/-! 5:2:21. Both instances of the name come after the reply begins. The first follows its opening question. The final two words follow the second occurrence. This locates the attribution without converting the question into a ruling. -/
namespace Talmud.JudahHallahReply
open Catalog

def words : List String := ["רִבִּי", "בָּא", "בַּר", "כֹּהֶן", "בָּעֵא", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "כְּדִבְרֵי", "מִי", "שֶׁמְּחַיֵּיב", "בְּפֶרֶט", "מַהוּ", "שֶׁתְּהֵא", "חַיֶיבֶת", "בְּחַלָּה.", "אָמַר", "לֵיהּ", "וְלֹא", "רִבִּי", "יוּדָה", "הִיא", "וְסָבְרִנָן", "מֵימַר", "כָּל", "הָדָא", "הִילְכְתָא", "רִבִּי", "יוּדָה", "כְּבֵית", "שַׁמַּי."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 19).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 1 = ["יוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 4 = ["מַהוּ", "שֶׁתְּהֵא", "חַיֶיבֶת", "בְּחַלָּה."] ∧
     (words.drop 16).take 6 = ["אָמַר", "לֵיהּ", "וְלֹא", "רִבִּי", "יוּדָה", "הִיא"]) ∧
    (hits.length = 2 ∧ hits.headD 0 = 16 + 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 3 = ["כָּל", "הָדָא", "הִילְכְתָא"] ∧
     (words.drop 27).take 4 = ["רִבִּי", "יוּדָה", "כְּבֵית", "שַׁמַּי."]) ∧
    (hits.getLast?.getD 0 + 2 = 29 ∧ hits.getLast?.getD 0 + 4 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudahHallahReply
