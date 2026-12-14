import VerifiedTalmud.Catalog
/-! 2:1:1. Let n be the pressings the olives need, at least one. He allows the first only. He finishes the work in the usual way. -/
namespace Talmud.OlivesTurnedBeforeTheFestival
open Catalog

def words : List String := ["משנה:", "מִי", "שֶׁהָפַךְ", "אֶת", "זֵיתָיו", "וְאֵירְעוֹ", "אֵבֶל", "אוֹ", "אוֹנֶס", "אוֹ", "שֶׁהִטְעוּהוּ", "טוֹעֵן", "קוֹרָה", "רִאשׁוֹנָה", "וּמַנִּיחָהּ", "לְאַחַר", "הַמּוֹעֵד", "דִּבְרֵי", "רִבִּי", "יְהוּדָה.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "זוֹלֵף", "וְגוֹמֵר", "כְּדַרְכּוֹ:"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 3 = ["דִּבְרֵי", "רִבִּי", "יְהוּדָה."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר"]) else
  false

theorem textualCase (n done : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 6 = ["טוֹעֵן", "קוֹרָה", "רִאשׁוֹנָה", "וּמַנִּיחָהּ", "לְאַחַר", "הַמּוֹעֵד"]) ∧
    (1 ≤ n → done = 1 → done ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n done : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 23).take 3 = ["זוֹלֵף", "וְגוֹמֵר", "כְּדַרְכּוֹ:"]) ∧
    (done = n → n - done = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OlivesTurnedBeforeTheFestival
