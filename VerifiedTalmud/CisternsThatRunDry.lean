import VerifiedTalmud.Catalog
/-! 2:4:3. The first flag marks a reason that separates the two cisterns, the second one that would also reach the private well. Publicity would apply to his well too, so it fails. The flags are as above. A public cistern is expected to run dry and a private one is not, which does not reach the well. -/
namespace Talmud.CisternsThatRunDry
open Catalog

def words : List String := ["פיס׳.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "אִם", "הָיְתָה", "דֶרֶךְ", "הָרַבִּים", "מַפְסְקָתָהּ", "כול׳.", "מַה", "בֵין", "בּוֹר", "הָרַבִּים", "וּמַה", "בֵין", "בּוֹר", "הַיָּחִיד.", "בּוֹר", "הָרַבִּים", "יֵשׁ", "לוֹ", "קוֹל.", "בּוֹר", "הַיָּחִיד", "אֵין", "לוֹ", "קוֹל.", "מֵעַתָּה", "אֲפִילוּ", "לִבְאֵרוֹ.", "אֶלָּא", "בּוֹר", "הָרַבִּים", "מֵימָיו", "מְצוּיִין", "לְכַלּוֹת.", "בּוֹר", "הַיָּחִיד", "אֵין", "מֵימָיו", "מְצוּיִין", "לְכַלּוֹת."]

abbrev reasonHolds (separatesCisterns alsoCoversWell : Bool) := separatesCisterns && !alsoCoversWell

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 3 = ["מֵעַתָּה", "אֲפִילוּ", "לִבְאֵרוֹ."]) ∧
    (reasonHolds true true = false ∧ reasonHolds false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 6 = ["אֶלָּא", "בּוֹר", "הָרַבִּים", "מֵימָיו", "מְצוּיִין", "לְכַלּוֹת."]) ∧
    (reasonHolds true false = true ∧ reasonHolds false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CisternsThatRunDry
