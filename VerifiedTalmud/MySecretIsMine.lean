import VerifiedTalmud.Catalog
/-! 94a:7. The first flag marks the plea to fulfil the righteous one’s wish, the second the Voice’s permission. The Voice said “My secret is Mine”: the matter stays hidden even when the plea is made. The flags mark that looters have come and that looters of the looters have come. The statement is ascribed to Rava, and some say Rabbi Yitzḥak; plain Rabbi Yitzḥak is the catalog’s rabbi-yitzhak. Both waves must come first. -/
namespace Talmud.MySecretIsMine
open Catalog

def words : List String := ["אמר", "שר", "העולם", "לפניו", "רבש\"ע", "צביונו", "עשה", "לצדיק", "זה", "יצאה", "בת", "קול", "ואמרה", "רזי", "לי", "רזי", "לי", "אמר", "נביא", "אוי", "לי", "אוי", "לי", "עד", "מתי", "יצאה", "בת", "קול", "ואמרה", "(ישעיהו", "כד,", "טז)", "בוגדים", "בגדו", "ובגד", "בוגדים", "בגדו", "ואמר", "רבא", "ואיתימא", "ר'", "יצחק", "עד", "דאתו", "בזוזי", "ובזוזי", "דבזוזי"]

abbrev revealed (righteousAsks voiceAllows : Bool) : Bool := righteousAsks && voiceAllows
abbrev messiahComes (looters lootersOfLooters : Bool) : Bool := looters && lootersOfLooters

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 37).take 2 = ["ואמר", "רבא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 40).take 2 = ["ר'", "יצחק"]) else
  false

theorem textualCase (r v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 9).take 8 = ["יצאה", "בת", "קול", "ואמרה", "רזי", "לי", "רזי", "לי"]) ∧
    (revealed true false = false ∧ revealed r v = (r && v)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases v <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 42).take 5 = ["עד", "דאתו", "בזוזי", "ובזוזי", "דבזוזי"]) ∧
    (messiahComes true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MySecretIsMine
