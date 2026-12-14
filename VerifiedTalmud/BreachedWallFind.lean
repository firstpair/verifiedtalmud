import VerifiedTalmud.Catalog
/-! 10:6:3. Two equal shares make up the whole place of the wall. The flag marks the view that half belongs to each. The paragraph does not say which of Rav and Shmuel held which view. -/
namespace Talmud.BreachedWallFind
open Catalog

def words : List String := ["כּוֹתֵל", "שֶׁבֵּין", "שְׁתֵי", "מְחִיצוֹת", "וְנִפְרָץ.", "רַב", "וּשְׁמוּאֵל.", "חַד", "אָמַר.", "מֶחֱצָה", "לָזֶה", "וּמֶחֱצָה", "לָזֶה.", "וְחַד", "אָמַר.", "כּוּלּוֹ", "לָזֶה", "וְכוּלּוֹ", "לָזֶה.", "מַה", "מַפְקָה", "מִבֵּינֵיהוֹן.", "מָצָא", "מְצִיאָה.", "מָאן", "דָּמַר.", "מֶחֱצָה", "לָזֶה", "וּמֶחֱצָה", "לָזֶה.", "מֵחֶצְיוֹ", "וְהֵילֵךְ", "לָזֶה", "וּמֵחֶצְיוֹ", "וְהֵילֵךְ", "לָזֶה.", "וּמָאן", "דָּמַר.", "כּוּלּוֹ", "לָזֶה", "וְכוּלּוֹ", "לָזֶה.", "הַמּוֹצֵא", "זָכָה."]

abbrev finderKeeps (halves : Bool) := !halves

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["רַב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["וּשְׁמוּאֵל."]) else
  false

theorem textualCase (h w : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["מֶחֱצָה", "לָזֶה", "וּמֶחֱצָה", "לָזֶה."]) ∧
    (h + h = w → 2 * h = w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 38).take 6 = ["כּוּלּוֹ", "לָזֶה", "וְכוּלּוֹ", "לָזֶה.", "הַמּוֹצֵא", "זָכָה."]) ∧
    (finderKeeps h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BreachedWallFind
