import VerifiedTalmud.Catalog
/-! 11:2:5. Encode the contrast in the readings of “his brother” by a positive part and a full share. On a bounded scale Rabbi Yehuda’s broader test alone accepts the strictly intermediate cases. No numerical share is specified in the text. In this abstract model at least three states, none, part and whole, are needed to witness the difference. A yes-or-no scale alone would erase it. -/
namespace Talmud.YehudaAndPartialKinship
open Catalog

def words : List String := ["מַה", "טַעֲמָא", "דְרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה.", "מִבְּנֵי", "יִשְׂרָאֵל.", "מַה", "טַעֲמוֹן", "דְּרַבָּנִין.", "מֵאֶחָיו.", "לֹא", "מִבָּנָיו.", "מַה", "טַעֲמָא", "דְרִבִּי", "יְהוּדָה.", "מֵאֶחָיו.", "אֲפִילו", "מִקְצַת", "אָחִיו.", "מַה", "טַעֲמוֹן", "דְּרַבָּנִין.", "מֵאֶחָיו.", "עַד", "שֶׁיְּהֵא", "כוּלּוֹ", "אָחִיו."]

def part (n : Nat) := 0 < n
def full (n total : Nat) := n = total

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 2).take 4 = ["דְרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["דְרִבִּי", "יְהוּדָה."]) else
  false

theorem textualCase (n t : Nat) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 3 = ["אֲפִילו", "מִקְצַת", "אָחִיו."] ∧
     (words.drop 26).take 4 = ["עַד", "שֶׁיְּהֵא", "כוּלּוֹ", "אָחִיו."]) ∧
    (n ≤ t → ((part n ∧ ¬ full n t) ↔ 0 < n ∧ n < t)) := by
  refine ⟨by decide, ?_⟩
  unfold part full
  omega

theorem consequence (t : Nat) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 5 = ["מַה", "טַעֲמָא", "דְרִבִּי", "יְהוּדָה.", "מֵאֶחָיו."] ∧
     (words.drop 8).take 4 = ["מַה", "טַעֲמוֹן", "דְּרַבָּנִין.", "מֵאֶחָיו."]) ∧
    ((∃ n, n ≤ t ∧ part n ∧ ¬ full n t) ↔ 2 ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold part full
  constructor
  · rintro ⟨n,h,g,k⟩; omega
  · intro h; exact ⟨1,by omega,by omega,by omega⟩

end Talmud.YehudaAndPartialKinship
