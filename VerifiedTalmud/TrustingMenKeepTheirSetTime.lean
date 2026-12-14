import VerifiedTalmud.Catalog
/-! 9:13:7. The first flag marks trust in Torah, as Rebbi Ze‘ira defines the “trusting men”; the second that he is called to a deal. He keeps his set time. The first flag marks that the gain is destined, the second that he waits. If destined, it comes. -/
namespace Talmud.TrustingMenKeepTheirSetTime
open Catalog

def words : List String := ["וּפָסְקוּ", "אַנְשֵׁי", "אֲמָנָה.", "אָמַר", "רִבִּי", "זְעִירָא.", "אַנְשֵׁי", "אֲמָנָה", "תוֹרָה.", "כְּהָדָא", "חַד", "רְבִי", "הֲוָה", "קְרֵי", "לֵיהּ", "לְאַחֲוָה", "בְּצוֹר", "וַהֲווֹן", "צְוָוחִין", "בִּפְרַגְמַטַּיָּא", "וָהֲוָה", "אֲמַר.", "לֵית", "אֲנָא", "מְבַטְּלָה", "עֹנָתִי.", "אִין", "חֲמֵי", "לְמֵיתֵי.", "מֵיתֵי", "הוּא."]

abbrev keepsSetTime (trustsInTorah businessCalls : Bool) := trustsInTorah || (trustsInTorah && businessCalls)
abbrev comesAnyway (destined waits : Bool) := destined || (destined && waits)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 3 = ["אָמַר", "רִבִּי", "זְעִירָא."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 22).take 4 = ["לֵית", "אֲנָא", "מְבַטְּלָה", "עֹנָתִי."]) ∧
    (keepsSetTime true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 26).take 5 = ["אִין", "חֲמֵי", "לְמֵיתֵי.", "מֵיתֵי", "הוּא."]) ∧
    (comesAnyway true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TrustingMenKeepTheirSetTime
