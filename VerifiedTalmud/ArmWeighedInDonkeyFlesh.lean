import VerifiedTalmud.Catalog
/-! 19b:2–3. He inserts his arm to the elbow into a full barrel, then refills the spilled water with donkey flesh, sinews and bones; when the flesh displaces as much as the limb did, its weight is the weight he pledged. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. Donkey flesh, sinews and bones together, as in a human limb; the verse “whose flesh is as the flesh of donkeys” is a reminder, not a proof. -/
namespace Talmud.ArmWeighedInDonkeyFlesh
open Catalog

def paragraph2 : List String := ["משקל", "ידי", "עלי", "וכו':", "ת\"ר", "משקל", "ידי", "ומשקל", "רגלי", "עלי", "רבי", "יהודה", "אומר", "מביא", "חבית", "וממלא", "מים", "ומכניס", "ביד", "עד", "האציל", "וברגל", "עד", "הארכובה"]
def paragraph3 : List String := ["ושוקל", "בשר", "חמור", "גידים", "ועצמות", "ונותן", "לתוכה", "עד", "שתתמלא", "ואע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "(יחזקאל", "כג,", "כ)", "אשר", "בשר", "חמורים", "בשרם"]

def words : List String := paragraph2 ++ paragraph3
abbrev pledgeMet (fleshDisplacement limbDisplacement : Nat) : Bool := decide (fleshDisplacement = limbDisplacement)
abbrev measureWith (flesh sinews bones : Bool) : Bool := flesh && sinews && bones

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 4 = ["ומכניס", "ביד", "עד", "האציל"]) ∧
    (pledgeMet a a = true) := by
  refine ⟨by decide, ?_⟩
  simp [pledgeMet]

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 4 = ["בשר", "חמור", "גידים", "ועצמות"]) ∧
    (measureWith true true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ArmWeighedInDonkeyFlesh
