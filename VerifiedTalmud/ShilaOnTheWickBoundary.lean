import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2:5:3. The location of what is saved distinguishes the two cases. The specific geographic attribution is preserved without merging Shila with an unqualified namesake. Keeping the source fixed preserves the classification. Moving from outside to the wick changes it. The answer supplies a distinction without stating a penalty. -/
namespace Talmud.ShilaOnTheWickBoundary
open Catalog

def words : List String := ["מַה", "בֵּין", "הַמַּצִּיל", "מִמָּה", "שֶׁבַּנֵּר", "מַה", "בֵּין", "הַמַּצִּיל", "מִמָּה", "שֶׁבַּזַיִת.", "רַבָּנִן", "דְּקַיְסָרִין", "בְּשֵׁם", "רִבִּי", "שִׁילָא", "דִינָוֶה.", "לֹא", "דוֹמֶה", "הַמַּצִּיל", "מִגּוּפָהּ", "שֶׁלִּפְתִילָה", "לַמַּצִּיל", "חוּץ", "מִגּוּפָהּ", "שֶׁלִּפְתִילָה."]

inductive Source where | wick | outside deriving DecidableEq
abbrev sameCase (x y : Source) := decide (x = y)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-shila-of-naveh» then decide ((words.drop 13).take 3 = ["רִבִּי", "שִׁילָא", "דִינָוֶה."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-shila-of-naveh» = true ∧
     (words.drop 10).take 6 = ["רַבָּנִן", "דְּקַיְסָרִין", "בְּשֵׁם", "רִבִּי", "שִׁילָא", "דִינָוֶה."] ∧
     (words.drop 16).take 9 = ["לֹא", "דוֹמֶה", "הַמַּצִּיל", "מִגּוּפָהּ", "שֶׁלִּפְתִילָה", "לַמַּצִּיל", "חוּץ", "מִגּוּפָהּ", "שֶׁלִּפְתִילָה."]) ∧
    (sameCase .wick .outside = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-shila-of-naveh» = true ∧
     (words.drop 0).take 10 = ["מַה", "בֵּין", "הַמַּצִּיל", "מִמָּה", "שֶׁבַּנֵּר", "מַה", "בֵּין", "הַמַּצִּיל", "מִמָּה", "שֶׁבַּזַיִת."]) ∧
    (sameCase .outside .outside = true ∧ sameCase .outside .wick = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShilaOnTheWickBoundary
